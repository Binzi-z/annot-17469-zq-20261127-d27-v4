package main

import (
	"math/rand"
	"reflect"
	"testing"
)

func demoByName(t *testing.T, name string) *Program {
	t.Helper()
	for _, p := range buildDemoFlows() {
		if p.Name == name {
			return p
		}
	}
	t.Fatalf("demo flow %q not found", name)
	return nil
}

// The naive flow terminates early depending on sensitive state: the analyzer
// must report the earliest diverging abstract instruction and produce two
// step-by-step re-verifiable evidence artifacts.
func TestNaiveFlowDiverges(t *testing.T) {
	p := demoByName(t, "naive-compare")
	v := Analyze(p)
	if v.Kind != VDivergent {
		t.Fatalf("verdict = %s, want DIVERGENT\n%s", v.Kind, p.Dump())
	}
	if v.DivergeInstr < 0 || v.DivergeStep < 0 {
		t.Fatalf("missing divergence location: step=%d instr=%d", v.DivergeStep, v.DivergeInstr)
	}
	fa, fb := splitEvidence(v.Ev)
	if err := VerifyEvidence(p, fa, fb); err != nil {
		t.Fatalf("evidence does not re-verify: %v", err)
	}
	// The independent reference must agree.
	if rv := Reference(p); rv.Kind != VDivergent || rv.DivergeStep != v.DivergeStep {
		t.Fatalf("reference disagrees: %s step %d vs analyzer step %d", rv.Kind, rv.DivergeStep, v.DivergeStep)
	}
}

// The padded flow keeps sensitive state out of control decisions: secure.
func TestPaddedFlowSecure(t *testing.T) {
	p := demoByName(t, "padded-compare")
	if v := Analyze(p); v.Kind != VSecure {
		t.Fatalf("verdict = %s (%s), want SECURE", v.Kind, v.Reason)
	}
	if v := Reference(p); v.Kind != VSecure {
		t.Fatalf("reference verdict = %s (%s), want SECURE", v.Kind, v.Reason)
	}
}

// A secret-dependent loop bound without a declared public maximum cannot be
// bounded: the audit must explicitly defer.
func TestUnboundedFlowDefers(t *testing.T) {
	p := demoByName(t, "unbounded-retry")
	if v := Analyze(p); v.Kind != VDefer {
		t.Fatalf("analyzer verdict = %s, want DEFER", v.Kind)
	}
	if v := Reference(p); v.Kind != VDefer {
		t.Fatalf("reference verdict = %s, want DEFER", v.Kind)
	}
}

// Merged branches: equal-cost arms merge cleanly (secure); different-cost
// arms expose the sensitive condition through the public step count.
func TestMergedBranches(t *testing.T) {
	equal := &Program{Name: "merge-equal", NumRegs: 4, NumSecrets: 1, PubLens: []int{1}}
	equal.Roots = []*Node{
		Sec(1, 0),
		Branch(1, []*Node{Delay(2)}, []*Node{Delay(2)}), // arms merge after equal cost
		Delay(1),
		Ret(0),
	}
	equal.AssignIDs()
	if v := Analyze(equal); v.Kind != VSecure {
		t.Fatalf("equal-cost merged branch: verdict = %s, want SECURE", v.Kind)
	}
	if v := Reference(equal); v.Kind != VSecure {
		t.Fatalf("equal-cost merged branch: reference = %s, want SECURE", v.Kind)
	}

	unequal := &Program{Name: "merge-unequal", NumRegs: 4, NumSecrets: 1, PubLens: []int{1}}
	unequal.Roots = []*Node{
		Sec(1, 0),
		Branch(1, []*Node{Delay(2)}, []*Node{Delay(1)}),
		Delay(1),
		Ret(0),
	}
	unequal.AssignIDs()
	av, rv := Analyze(unequal), Reference(unequal)
	if av.Kind != VDivergent || rv.Kind != VDivergent {
		t.Fatalf("unequal merged branch: analyzer=%s reference=%s, want both DIVERGENT", av.Kind, rv.Kind)
	}
	if av.DivergeStep != rv.DivergeStep {
		t.Fatalf("divergence step mismatch: analyzer=%d reference=%d", av.DivergeStep, rv.DivergeStep)
	}
}

// Conditional early return: one arm returns immediately, the other continues;
// the traces have different lengths.
func TestConditionalEarlyReturn(t *testing.T) {
	p := &Program{Name: "early-return", NumRegs: 4, NumSecrets: 1, PubLens: []int{1}}
	p.Roots = []*Node{
		Sec(1, 0),
		Branch(1,
			[]*Node{Ret(2)},               // reject early
			[]*Node{Delay(1), Delay(1), Ret(0)}), // full-length success path
	}
	p.AssignIDs()
	av, rv := Analyze(p), Reference(p)
	if av.Kind != VDivergent || rv.Kind != VDivergent {
		t.Fatalf("early return: analyzer=%s reference=%s, want both DIVERGENT", av.Kind, rv.Kind)
	}
	if av.DivergeStep != rv.DivergeStep {
		t.Fatalf("divergence step mismatch: analyzer=%d reference=%d", av.DivergeStep, rv.DivergeStep)
	}
	// One trace ended: exactly one side has no instruction at the divergence.
	if av.Ev.IDA >= 0 && av.Ev.IDB >= 0 {
		t.Fatalf("early return should leave one side terminated, got IDA=%d IDB=%d", av.Ev.IDA, av.Ev.IDB)
	}
	fa, fb := splitEvidence(av.Ev)
	if err := VerifyEvidence(p, fa, fb); err != nil {
		t.Fatalf("evidence does not re-verify: %v", err)
	}
}

// Empty loops: a zero-trip loop is invisible and secure; a secret-dependent
// trip count (0 or 1) with a declared maximum is bounded but divergent.
func TestEmptyAndBoundedLoops(t *testing.T) {
	empty := &Program{Name: "empty-loop", NumRegs: 4, NumSecrets: 1, PubLens: []int{1}}
	empty.Roots = []*Node{
		Sec(1, 0),
		LoopImm(0, 0, []*Node{Delay(1)}), // body never executes
		Delay(1),
		Ret(0),
	}
	empty.AssignIDs()
	if v := Analyze(empty); v.Kind != VSecure {
		t.Fatalf("empty loop: verdict = %s, want SECURE", v.Kind)
	}
	if v := Reference(empty); v.Kind != VSecure {
		t.Fatalf("empty loop: reference = %s, want SECURE", v.Kind)
	}

	secretTrip := &Program{Name: "secret-trip", NumRegs: 4, NumSecrets: 1, PubLens: []int{1}}
	secretTrip.Roots = []*Node{
		Sec(1, 0),
		LoopReg(1, 1, []*Node{Delay(1)}), // 0 or 1 iterations, declared max 1
		Ret(0),
	}
	secretTrip.AssignIDs()
	av, rv := Analyze(secretTrip), Reference(secretTrip)
	if av.Kind != VDivergent || rv.Kind != VDivergent {
		t.Fatalf("secret trip count: analyzer=%s reference=%s, want both DIVERGENT", av.Kind, rv.Kind)
	}
	if av.DivergeStep != rv.DivergeStep {
		t.Fatalf("divergence step mismatch: analyzer=%d reference=%d", av.DivergeStep, rv.DivergeStep)
	}
}

// The taint-pruning analyzer and the exhaustive reference must agree on a
// generated corpus of short programs (merged branches, conditional early
// returns, empty loops, bounded/unbounded secret loops).
func TestCorpusAgreement(t *testing.T) {
	corpus := genCorpus(20261128, 400)
	for _, p := range corpus {
		av, rv := Analyze(p), Reference(p)
		if av.Kind != rv.Kind {
			t.Fatalf("verdict mismatch on %s: analyzer=%s (%s) reference=%s (%s)\n%s",
				p.Name, av.Kind, av.Reason, rv.Kind, rv.Reason, p.Dump())
		}
		if av.Kind == VDivergent && av.DivergeStep != rv.DivergeStep {
			t.Fatalf("divergence step mismatch on %s: analyzer=%d reference=%d\n%s",
				p.Name, av.DivergeStep, rv.DivergeStep, p.Dump())
		}
		if av.Kind == VDivergent {
			fa, fb := splitEvidence(av.Ev)
			if err := VerifyEvidence(p, fa, fb); err != nil {
				t.Fatalf("evidence for %s does not re-verify: %v", p.Name, err)
			}
		}
	}
}

// Tampered evidence must be rejected by step-by-step re-verification.
func TestEvidenceTampering(t *testing.T) {
	p := demoByName(t, "naive-compare")
	v := Analyze(p)
	if v.Kind != VDivergent {
		t.Fatalf("verdict = %s, want DIVERGENT", v.Kind)
	}
	fa, fb := splitEvidence(v.Ev)

	badStep := *fa
	badStep.DivergeStep++
	if err := VerifyEvidence(p, &badStep, fb); err == nil {
		t.Fatal("tampered divergence step accepted")
	}

	badTrace := *fb
	badTrace.Trace = append([]TraceEntry(nil), fb.Trace...)
	badTrace.Trace[0].Cost++
	if err := VerifyEvidence(p, fa, &badTrace); err == nil {
		t.Fatal("tampered trace accepted")
	}

	badSecret := *fb
	badSecret.Secret = append([]bool(nil), fa.Secret...)
	if err := VerifyEvidence(p, fa, &badSecret); err == nil {
		t.Fatal("identical sensitive states accepted")
	}
}

// Fixed-seed generation is deterministic.
func TestFixedSeedDeterminism(t *testing.T) {
	a := genSubs(17469, 200)
	b := genSubs(17469, 200)
	for i := range a {
		if a[i].BoundNode.Imm != b[i].BoundNode.Imm {
			t.Fatalf("sub %d: bound %d vs %d under the same seed", i, a[i].BoundNode.Imm, b[i].BoundNode.Imm)
		}
		va, vb := Analyze(a[i].Prog), Analyze(b[i].Prog)
		if va.Kind != vb.Kind || va.DivergeStep != vb.DivergeStep {
			t.Fatalf("sub %d: verdicts differ under the same seed", i)
		}
	}
}

// Changing one loop bound must re-verify only the contexts that reference the
// changed subroutine, and the result must equal a full recomputation.
func TestIncrementalReverification(t *testing.T) {
	const numSubs = 1000
	subs := genSubs(17469, numSubs)
	ctxs := genContexts(rand.New(rand.NewSource(17470)), 300, numSubs)
	e := NewEngine(subs, ctxs)

	target := ctxs[0].SubIDs[0]
	want := map[int]bool{}
	for i, c := range ctxs {
		for _, id := range c.SubIDs {
			if id == target {
				want[i] = true
			}
		}
	}
	if len(want) == 0 {
		t.Fatal("chosen subroutine is referenced by no context")
	}

	newBound := (subs[target].BoundNode.Imm + 1) % 4
	got := e.ChangeLoopBound(target, newBound)

	gotSet := map[int]bool{}
	for _, id := range got {
		gotSet[id] = true
	}
	if !reflect.DeepEqual(want, gotSet) {
		t.Fatalf("re-verified contexts = %v, want exactly %v", gotSet, want)
	}
	if len(e.LastReverifiedSubs) != 1 || e.LastReverifiedSubs[0] != target {
		t.Fatalf("re-analyzed subroutines = %v, want only [%d]", e.LastReverifiedSubs, target)
	}

	full := NewEngine(subs, ctxs)
	for i := range ctxs {
		if e.CtxVerdict(i) != full.CtxVerdict(i) {
			t.Fatalf("context %d: incremental verdict %s != full recompute %s",
				i, e.CtxVerdict(i), full.CtxVerdict(i))
		}
	}
}
