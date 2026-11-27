package main

import (
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
)

// buildDemoFlows returns the two fully fictional authentication-check flows
// (plus a third unanalyzable one). Return codes: 0 = success, 1 = failure,
// 2 = reject. Secret flags model per-slot sensitive comparison outcomes.
func buildDemoFlows() []*Program {
	// Flow 1 "naive-compare": nested sensitive branches with conditional
	// early returns — the public step count reveals how far the sensitive
	// comparison progressed before the flow terminated early.
	naive := &Program{Name: "naive-compare", NumRegs: 6, NumSecrets: 3, PubLens: []int{16}}
	naive.Roots = []*Node{
		Sec(1, 0), Sec(2, 1), Sec(3, 2),
		Branch(1,
			[]*Node{ // slot 0 matches
				Branch(2,
					[]*Node{ // slot 1 matches
						Branch(3,
							[]*Node{Delay(4), Ret(0)}, // success
							[]*Node{Delay(1), Ret(2)}), // reject at slot 2
					},
					[]*Node{Delay(1), Ret(1)}), // failure at slot 1
			},
			[]*Node{Delay(1), Ret(2)}), // reject at slot 0
	}
	naive.AssignIDs()

	// Flow 2 "padded-compare": sensitive state only ever flows into data
	// registers, never into a control decision; loop bound is public; the
	// public branch has equal-cost merged arms. Step counts are independent
	// of the sensitive state.
	padded := &Program{Name: "padded-compare", NumRegs: 6, NumSecrets: 3, PubLens: []int{16}}
	padded.Roots = []*Node{
		Sec(1, 0), Sec(2, 1), Sec(3, 2),
		Pub(4, 0),
		Mix(5, 1, 2),
		Mix(5, 5, 3), // fold sensitive flags into data only
		LoopImm(3, 3, []*Node{Delay(1)}),
		Branch(4, []*Node{Delay(2)}, []*Node{Delay(2)}), // public cond, merged equal-cost arms
		Delay(2),
		Ret(0),
	}
	padded.AssignIDs()

	// Flow 3 "unbounded-retry": the loop bound depends on sensitive state and
	// no public upper bound is declared — the audit must defer (暂缓).
	unbounded := &Program{Name: "unbounded-retry", NumRegs: 6, NumSecrets: 1, PubLens: []int{16}}
	unbounded.Roots = []*Node{
		Sec(1, 0),
		Const(2, 1),
		Mix(3, 2, 1), // bound = 1 + secretBit
		LoopReg(3, -1, []*Node{Delay(1)}),
		Ret(0),
	}
	unbounded.AssignIDs()

	return []*Program{naive, padded, unbounded}
}

func demoFlowByName(name string) *Program {
	for _, p := range buildDemoFlows() {
		if p.Name == name {
			return p
		}
	}
	return nil
}

func runDemo() {
	for _, p := range buildDemoFlows() {
		v := Analyze(p)
		fmt.Printf("== flow %q ==\n", p.Name)
		switch v.Kind {
		case VSecure:
			fmt.Println("  verdict: SECURE — public step counts are independent of the sensitive state in every public grouping")
		case VDefer:
			fmt.Printf("  verdict: DEFER (暂缓) — %s\n", v.Reason)
		case VDivergent:
			fmt.Printf("  verdict: DIVERGENT — earliest step divergence at public step %d, abstract instruction #%d (run A: #%d, run B: #%d; -1 = run already terminated), public length %d\n",
				v.Ev.DivergeStep, v.DivergeInstr, v.Ev.IDA, v.Ev.IDB, v.Ev.PublicLen)
			fmt.Printf("  paired states: ret A=%d vs ret B=%d (0=success 1=failure 2=reject)\n", v.Ev.RetA, v.Ev.RetB)
			fa, fb := splitEvidence(v.Ev)
			fileA := p.Name + "_evidence_runA.json"
			fileB := p.Name + "_evidence_runB.json"
			if err := writeJSON(fileA, fa); err != nil {
				fmt.Println("  evidence write error:", err)
				continue
			}
			if err := writeJSON(fileB, fb); err != nil {
				fmt.Println("  evidence write error:", err)
				continue
			}
			fmt.Printf("  evidence (two re-verifiable artifacts): %s , %s\n", fileA, fileB)
			if err := VerifyEvidence(p, fa, fb); err != nil {
				fmt.Println("  evidence self-check FAILED:", err)
			} else {
				fmt.Println("  evidence self-check: OK (re-executed step by step)")
			}
		}
	}
}

func writeJSON(path string, v any) error {
	data, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(data, '\n'), 0o644)
}

func runVerify(flowName, fileA, fileB string) {
	p := demoFlowByName(flowName)
	if p == nil {
		fmt.Println("unknown demo flow:", flowName)
		os.Exit(2)
	}
	var fa, fb EvidenceFile
	if err := readJSON(fileA, &fa); err != nil {
		fmt.Println("cannot read", fileA, ":", err)
		os.Exit(1)
	}
	if err := readJSON(fileB, &fb); err != nil {
		fmt.Println("cannot read", fileB, ":", err)
		os.Exit(1)
	}
	if err := VerifyEvidence(p, &fa, &fb); err != nil {
		fmt.Println("evidence verification FAILED:", err)
		os.Exit(1)
	}
	fmt.Printf("evidence verified step by step: divergence at public step %d, abstract instruction #%d\n",
		fa.DivergeStep, primaryInstr(fa.SelfID, fb.SelfID))
}

func readJSON(path string, v any) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	return json.Unmarshal(data, v)
}

// runScale builds 1000 synthetic subroutines from a fixed seed, verifies all
// contexts, then bumps one loop bound and shows that only the contexts
// referencing that subroutine are re-verified.
func runScale() {
	const numSubs = 1000
	subs := genSubs(17469, numSubs)
	ctxs := genContexts(rand.New(rand.NewSource(17470)), 300, numSubs)
	e := NewEngine(subs, ctxs)

	var counts [3]int
	for i := range subs {
		counts[e.SubVerdict(i).Kind]++
	}
	fmt.Printf("generated %d subroutines (fixed seed 17469), %d contexts\n", numSubs, len(ctxs))
	fmt.Printf("subroutine verdicts: secure=%d divergent=%d defer=%d\n",
		counts[VSecure], counts[VDivergent], counts[VDefer])

	target := ctxs[0].SubIDs[0]
	newBound := (subs[target].BoundNode.Imm + 1) % 4
	affected := e.ChangeLoopBound(target, newBound)
	fmt.Printf("changed loop bound of sub%04d to %d -> re-verified %d subroutine(s) and %d context(s): %v\n",
		target, newBound, len(e.LastReverifiedSubs), len(affected), affected)

	// Cross-check against a full recomputation.
	full := NewEngine(subs, ctxs)
	mismatch := 0
	for i := range ctxs {
		if e.CtxVerdict(i) != full.CtxVerdict(i) {
			mismatch++
		}
	}
	fmt.Printf("full-recompute cross-check: %d mismatched context verdict(s)\n", mismatch)
}
