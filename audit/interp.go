package main

// TraceEntry records one executed synthetic instruction: the public step at
// which it started and its public cost. The observable behaviour of a run is
// exactly the cost sequence (plus where the run stops); instruction numbers
// are carried along so divergence can be reported and re-verified.
type TraceEntry struct {
	Step int `json:"step"`
	ID   int `json:"instr"`
	Cost int `json:"cost"`
}

// LoopObs is a runtime observation of one loop entry, used by the independent
// reference to decide deferral without any static taint reasoning.
type LoopObs struct {
	ID          int
	Count       int
	MaxBound    int
	SecretBound bool
}

// RunResult is the outcome of one concrete synthetic run.
type RunResult struct {
	Trace     []TraceEntry
	Steps     int  // total public steps
	Ret       int  // return code, -1 if the program fell off the end
	ObligFail bool // a loop-bound proof obligation failed (unprovable upper bound)
	Overflow  bool // fuel exhausted: no step upper bound could be established
	Loops     []LoopObs
}

// fuelLimit bounds any single run; exceeding it means we cannot establish a
// step upper bound and the audit must defer.
const fuelLimit = 1_000_000

type machine struct {
	reg     []int
	lab     []Label
	pub     []int
	sec     []bool
	step    int
	halted  bool
	res     RunResult
}

// Run executes p with a canonical public input of length pubLen (all zero —
// the audit fixes the public input and varies only the sensitive state) and
// the given secret flag assignment.
func Run(p *Program, pubLen int, sec []bool) RunResult {
	m := &machine{
		reg: make([]int, p.NumRegs),
		lab: make([]Label, p.NumRegs),
		pub: make([]int, pubLen),
		sec: sec,
	}
	m.res.Ret = -1
	m.execList(p.Roots)
	m.res.Steps = m.step
	return m.res
}

func (m *machine) emit(id, cost int) {
	if m.halted || m.res.ObligFail || m.res.Overflow {
		return
	}
	m.res.Trace = append(m.res.Trace, TraceEntry{Step: m.step, ID: id, Cost: cost})
	m.step += cost
	if m.step > fuelLimit {
		m.res.Overflow = true
	}
}

func (m *machine) execList(ns []*Node) {
	for _, n := range ns {
		if m.halted || m.res.ObligFail || m.res.Overflow {
			return
		}
		m.execNode(n)
	}
}

func (m *machine) execNode(n *Node) {
	switch n.Kind {
	case KConst:
		m.emit(n.ID, 1)
		m.reg[n.Dst] = n.Imm
		m.lab[n.Dst] = LPublic
	case KPublic:
		m.emit(n.ID, 1)
		v := 0
		if n.Imm >= 0 && n.Imm < len(m.pub) {
			v = m.pub[n.Imm]
		}
		m.reg[n.Dst] = v
		m.lab[n.Dst] = LPublic
	case KSecret:
		m.emit(n.ID, 1)
		v := 0
		if n.SecIdx >= 0 && n.SecIdx < len(m.sec) && m.sec[n.SecIdx] {
			v = 1
		}
		m.reg[n.Dst] = v
		m.lab[n.Dst] = LSecret
	case KMix:
		m.emit(n.ID, 1)
		m.reg[n.Dst] = m.reg[n.A] + m.reg[n.B]
		m.lab[n.Dst] = joinLabel(m.lab[n.A], m.lab[n.B])
	case KDelay:
		// Declared allowed-latency operation: costs Imm public steps.
		m.emit(n.ID, n.Imm)
	case KBranch:
		m.emit(n.ID, 1)
		if m.reg[n.Cond] != 0 {
			m.execList(n.Then)
		} else {
			m.execList(n.Else)
		}
	case KLoop:
		m.emit(n.ID, 1) // bound evaluation is one public step
		count := n.Imm
		boundLabel := LPublic
		if n.BoundReg >= 0 {
			count = m.reg[n.BoundReg]
			boundLabel = m.lab[n.BoundReg]
		}
		if count < 0 {
			count = 0
		}
		m.res.Loops = append(m.res.Loops, LoopObs{
			ID:          n.ID,
			Count:       count,
			MaxBound:    n.MaxBound,
			SecretBound: boundLabel == LSecret,
		})
		// Proof obligations for a public step upper bound:
		//  - a secret-dependent bound must carry a declared public maximum;
		//  - the actual count must never exceed the declared maximum.
		if boundLabel == LSecret && n.MaxBound < 0 {
			m.res.ObligFail = true
			return
		}
		if n.MaxBound >= 0 && count > n.MaxBound {
			m.res.ObligFail = true
			return
		}
		for i := 0; i < count; i++ {
			m.execList(n.Body)
			if m.halted || m.res.ObligFail || m.res.Overflow {
				return
			}
		}
	case KRet:
		m.emit(n.ID, 1)
		m.res.Ret = n.Imm
		m.halted = true
	}
}

func joinLabel(a, b Label) Label {
	if a == LSecret || b == LSecret {
		return LSecret
	}
	return LPublic
}
