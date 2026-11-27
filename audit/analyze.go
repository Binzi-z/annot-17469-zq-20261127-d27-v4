package main

import (
	"fmt"
	"sort"
)

// VKind is the audit verdict.
type VKind int

const (
	VSecure    VKind = iota // no secret-dependent step divergence in any public grouping
	VDivergent              // two equal-public-length states diverge in public steps
	VDefer                  // 暂缓: a public step upper bound cannot be proven
)

func (k VKind) String() string {
	switch k {
	case VSecure:
		return "SECURE"
	case VDivergent:
		return "DIVERGENT"
	case VDefer:
		return "DEFER"
	}
	return "?"
}

// Verdict is the outcome of auditing one program.
type Verdict struct {
	Kind         VKind
	Reason       string
	DivergeStep  int // public-step trace index of the earliest divergence, -1 if none
	DivergeInstr int // primary abstract instruction number at the divergence, -1 if none
	Ev           *Evidence
}

// Evidence is a pair of concrete synthetic runs (same public input length,
// different sensitive state) whose public step traces diverge. Both halves
// can be re-executed and checked step by step with VerifyEvidence.
type Evidence struct {
	Program     string
	PublicLen   int
	SecretA     []bool
	SecretB     []bool
	TraceA      []TraceEntry
	TraceB      []TraceEntry
	RetA        int
	RetB        int
	DivergeStep int
	IDA         int // abstract instruction number on trace A at DivergeStep, -1 if A already ended
	IDB         int // abstract instruction number on trace B at DivergeStep, -1 if B already ended
}

// EvidenceFile is one of the two re-verifiable evidence artifacts (one run).
type EvidenceFile struct {
	Program     string       `json:"program"`
	PublicLen   int          `json:"public_len"`
	Secret      []bool       `json:"secret"`
	Trace       []TraceEntry `json:"trace"`
	Ret         int          `json:"ret"`
	DivergeStep int          `json:"diverge_step"`
	SelfID      int          `json:"self_instr"`
	PeerID      int          `json:"peer_instr"`
}

// splitEvidence turns an Evidence into the two step-by-step re-verifiable
// artifacts (run A and run B).
func splitEvidence(ev *Evidence) (*EvidenceFile, *EvidenceFile) {
	a := &EvidenceFile{ev.Program, ev.PublicLen, ev.SecretA, ev.TraceA, ev.RetA, ev.DivergeStep, ev.IDA, ev.IDB}
	b := &EvidenceFile{ev.Program, ev.PublicLen, ev.SecretB, ev.TraceB, ev.RetB, ev.DivergeStep, ev.IDB, ev.IDA}
	return a, b
}

// firstDivergence compares the observable public-step behaviour of two runs:
// the sequence of instruction costs and the point where each run stops.
// It returns the trace index of the first difference.
func firstDivergence(a, b []TraceEntry) (int, bool) {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if a[i].Cost != b[i].Cost {
			return i, true
		}
	}
	if len(a) != len(b) {
		return n, true // one run terminated earlier than the other
	}
	return -1, false
}

// --- static taint pass -----------------------------------------------------

// absResult summarises the abstract (label-only) interpretation.
type absResult struct {
	relevant []bool // secret flags that can reach a control decision
	deferr   bool
	reason   string
}

func (a *absResult) markUsed(t uint64) {
	for i := 0; i < len(a.relevant) && i < 64; i++ {
		if t>>uint(i)&1 == 1 {
			a.relevant[i] = true
		}
	}
}

// abstract interprets the program over taint sets (bit i set = value may
// depend on secret flag i). Both arms of every branch are explored and
// joined; loop bodies are walked twice and joined with the pre-loop state
// (zero iterations are always possible). It identifies the secret flags that
// are relevant to control flow and detects statically that a secret-dependent
// loop bound lacks a declared public upper bound.
func (p *Program) abstract() absResult {
	res := absResult{relevant: make([]bool, p.NumSecrets)}
	taint := make([]uint64, p.NumRegs)
	var walk func(ns []*Node)
	walk = func(ns []*Node) {
		for _, n := range ns {
			switch n.Kind {
			case KConst, KPublic:
				taint[n.Dst] = 0
			case KSecret:
				if n.SecIdx >= 0 && n.SecIdx < 64 {
					taint[n.Dst] = 1 << uint(n.SecIdx)
				} else {
					taint[n.Dst] = 0
				}
			case KMix:
				taint[n.Dst] = taint[n.A] | taint[n.B]
			case KDelay:
				// no register effect
			case KBranch:
				res.markUsed(taint[n.Cond])
				saved := append([]uint64(nil), taint...)
				walk(n.Then)
				afterThen := append([]uint64(nil), taint...)
				copy(taint, saved)
				walk(n.Else)
				for i := range taint {
					taint[i] |= afterThen[i]
				}
			case KLoop:
				var bt uint64
				if n.BoundReg >= 0 {
					bt = taint[n.BoundReg]
				}
				if bt != 0 {
					res.markUsed(bt)
					if n.MaxBound < 0 {
						res.deferr = true
						res.reason = fmt.Sprintf(
							"loop #%d has a secret-dependent iteration bound without a declared public upper bound",
							n.ID)
					}
				}
				saved := append([]uint64(nil), taint...)
				walk(n.Body)
				walk(n.Body) // second pass reaches the taint fixpoint
				for i := range taint {
					taint[i] |= saved[i] // zero iterations keep the old state
				}
			case KRet:
				return // instructions after a return on this path are unreachable
			}
		}
	}
	walk(p.Roots)
	return res
}

// --- analyzer --------------------------------------------------------------

// Analyze audits p. It prunes the secret space with static taint (only flags
// that can reach a control decision are varied), then pairs equal-public-length
// runs item by item. It defers when a public step upper bound is unprovable.
func Analyze(p *Program) Verdict {
	abs := p.abstract()
	if abs.deferr {
		return Verdict{Kind: VDefer, Reason: abs.reason, DivergeStep: -1, DivergeInstr: -1}
	}
	var relIdx []int
	for i, r := range abs.relevant {
		if r {
			relIdx = append(relIdx, i)
		}
	}
	var assigns [][]bool
	if len(relIdx) == 0 {
		assigns = [][]bool{make([]bool, p.NumSecrets)}
	} else {
		for mask := 0; mask < 1<<uint(len(relIdx)); mask++ {
			s := make([]bool, p.NumSecrets)
			for bit, flag := range relIdx {
				if mask>>uint(bit)&1 == 1 {
					s[flag] = true
				}
			}
			assigns = append(assigns, s)
		}
	}
	return scanProgram(p, assigns)
}

// scanProgram runs every assignment in every public grouping and pairs the
// equal-length states item by item. Pairs are tried in increasing Hamming
// distance so the produced evidence is as close to a single-flag flip as
// possible. Shared by the analyzer and the independent reference; they differ
// only in which assignments they enumerate.
func scanProgram(p *Program, assigns [][]bool) Verdict {
	var best *Evidence
	for _, L := range p.PubLens {
		runs := make([]RunResult, len(assigns))
		for i, s := range assigns {
			runs[i] = Run(p, L, s)
			if runs[i].ObligFail {
				return Verdict{Kind: VDefer, DivergeStep: -1, DivergeInstr: -1,
					Reason: fmt.Sprintf("loop-bound proof obligation failed at public length %d; cannot prove a public step upper bound", L)}
			}
			if runs[i].Overflow {
				return Verdict{Kind: VDefer, DivergeStep: -1, DivergeInstr: -1,
					Reason: fmt.Sprintf("step fuel exhausted at public length %d; cannot prove a public step upper bound", L)}
			}
		}
		type pair struct{ i, j, h int }
		pairs := make([]pair, 0, len(assigns)*len(assigns)/2)
		for i := 0; i < len(assigns); i++ {
			for j := i + 1; j < len(assigns); j++ {
				pairs = append(pairs, pair{i, j, hamming(assigns[i], assigns[j])})
			}
		}
		sort.Slice(pairs, func(x, y int) bool {
			if pairs[x].h != pairs[y].h {
				return pairs[x].h < pairs[y].h
			}
			if pairs[x].i != pairs[y].i {
				return pairs[x].i < pairs[y].i
			}
			return pairs[x].j < pairs[y].j
		})
		for _, pr := range pairs {
			step, ok := firstDivergence(runs[pr.i].Trace, runs[pr.j].Trace)
			if !ok {
				continue
			}
			if best != nil && step >= best.DivergeStep {
				continue
			}
			idA, idB := -1, -1
			if step < len(runs[pr.i].Trace) {
				idA = runs[pr.i].Trace[step].ID
			}
			if step < len(runs[pr.j].Trace) {
				idB = runs[pr.j].Trace[step].ID
			}
			best = &Evidence{
				Program:     p.Name,
				PublicLen:   L,
				SecretA:     append([]bool(nil), assigns[pr.i]...),
				SecretB:     append([]bool(nil), assigns[pr.j]...),
				TraceA:      runs[pr.i].Trace,
				TraceB:      runs[pr.j].Trace,
				RetA:        runs[pr.i].Ret,
				RetB:        runs[pr.j].Ret,
				DivergeStep: step,
				IDA:         idA,
				IDB:         idB,
			}
		}
	}
	if best == nil {
		return Verdict{Kind: VSecure, DivergeStep: -1, DivergeInstr: -1}
	}
	return Verdict{
		Kind:         VDivergent,
		Reason:       fmt.Sprintf("public step traces diverge at step %d under public length %d", best.DivergeStep, best.PublicLen),
		DivergeStep:  best.DivergeStep,
		DivergeInstr: primaryInstr(best.IDA, best.IDB),
		Ev:           best,
	}
}

// primaryInstr picks the single abstract instruction number reported for a
// divergence: the instruction a terminated run failed to execute, else the
// smaller of the two (deterministic).
func primaryInstr(a, b int) int {
	if a < 0 {
		return b
	}
	if b < 0 {
		return a
	}
	if a < b {
		return a
	}
	return b
}

func hamming(a, b []bool) int {
	d := 0
	for i := range a {
		if a[i] != b[i] {
			d++
		}
	}
	return d
}

// --- evidence re-verification ----------------------------------------------

// VerifyEvidence re-executes both evidence runs against p and checks, step by
// step, that the recorded traces, return codes and divergence point reproduce
// exactly.
func VerifyEvidence(p *Program, fa, fb *EvidenceFile) error {
	if fa.Program != p.Name || fb.Program != p.Name {
		return fmt.Errorf("evidence names %q/%q do not match program %q", fa.Program, fb.Program, p.Name)
	}
	if fa.PublicLen != fb.PublicLen {
		return fmt.Errorf("evidence halves disagree on public length: %d vs %d", fa.PublicLen, fb.PublicLen)
	}
	if fa.DivergeStep != fb.DivergeStep {
		return fmt.Errorf("evidence halves disagree on divergence step: %d vs %d", fa.DivergeStep, fb.DivergeStep)
	}
	if len(fa.Secret) != p.NumSecrets || len(fb.Secret) != p.NumSecrets {
		return fmt.Errorf("evidence secret vectors do not match program's %d flags", p.NumSecrets)
	}
	if hamming(fa.Secret, fb.Secret) == 0 {
		return fmt.Errorf("evidence halves use identical sensitive state; nothing is paired")
	}
	runA := Run(p, fa.PublicLen, fa.Secret)
	runB := Run(p, fb.PublicLen, fb.Secret)
	if runA.ObligFail || runA.Overflow || runB.ObligFail || runB.Overflow {
		return fmt.Errorf("evidence runs no longer satisfy loop-bound proof obligations")
	}
	if err := checkTrace("A", runA, fa.Trace, fa.Ret); err != nil {
		return err
	}
	if err := checkTrace("B", runB, fb.Trace, fb.Ret); err != nil {
		return err
	}
	step, ok := firstDivergence(runA.Trace, runB.Trace)
	if !ok {
		return fmt.Errorf("re-executed runs do not diverge")
	}
	if step != fa.DivergeStep {
		return fmt.Errorf("re-executed divergence step %d != recorded %d", step, fa.DivergeStep)
	}
	idA, idB := -1, -1
	if step < len(runA.Trace) {
		idA = runA.Trace[step].ID
	}
	if step < len(runB.Trace) {
		idB = runB.Trace[step].ID
	}
	if idA != fa.SelfID || idB != fb.SelfID {
		return fmt.Errorf("divergence instructions (%d,%d) != recorded (%d,%d)", idA, idB, fa.SelfID, fb.SelfID)
	}
	if fa.PeerID != fb.SelfID || fb.PeerID != fa.SelfID {
		return fmt.Errorf("evidence halves do not cross-reference each other")
	}
	return nil
}

func checkTrace(tag string, run RunResult, trace []TraceEntry, ret int) error {
	if run.Ret != ret {
		return fmt.Errorf("run %s: return code %d != recorded %d", tag, run.Ret, ret)
	}
	if len(run.Trace) != len(trace) {
		return fmt.Errorf("run %s: trace length %d != recorded %d", tag, len(run.Trace), len(trace))
	}
	for i, e := range run.Trace {
		if e != trace[i] {
			return fmt.Errorf("run %s: trace entry %d is %+v, recorded %+v", tag, i, e, trace[i])
		}
	}
	return nil
}
