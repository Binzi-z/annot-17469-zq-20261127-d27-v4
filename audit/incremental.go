package main

// Sub is one synthetic subroutine under audit. BoundNode points at the
// immediate-bounded loop whose bound the incremental test mutates; Ver is
// bumped on every parameter change.
type Sub struct {
	ID        int
	Prog      *Program
	BoundNode *Node
	Ver       int
}

// Context is a verification context: a composite check whose verdict is the
// worst verdict of the subroutines it references.
type Context struct {
	ID     int
	SubIDs []int
}

// Engine caches per-subroutine and per-context verdicts and re-verifies
// incrementally: changing one loop bound only re-verifies the contexts that
// reference the changed subroutine.
type Engine struct {
	Subs     []*Sub
	Contexts []*Context

	subVerd []Verdict
	ctxVerd []VKind

	// Bookkeeping for the last pass (used by tests and the scale demo).
	LastReverifiedSubs []int
	LastReverifiedCtxs []int
}

func NewEngine(subs []*Sub, ctxs []*Context) *Engine {
	e := &Engine{Subs: subs, Contexts: ctxs}
	e.subVerd = make([]Verdict, len(subs))
	e.LastReverifiedSubs = nil
	for i, s := range subs {
		e.subVerd[i] = Analyze(s.Prog)
		e.LastReverifiedSubs = append(e.LastReverifiedSubs, i)
	}
	e.ctxVerd = make([]VKind, len(ctxs))
	e.LastReverifiedCtxs = nil
	for i := range ctxs {
		e.ctxVerd[i] = e.fold(i)
		e.LastReverifiedCtxs = append(e.LastReverifiedCtxs, i)
	}
	return e
}

// fold combines member verdicts: DEFER > DIVERGENT > SECURE.
func (e *Engine) fold(ctxID int) VKind {
	worst := VSecure
	for _, id := range e.Contexts[ctxID].SubIDs {
		switch e.subVerd[id].Kind {
		case VDefer:
			return VDefer
		case VDivergent:
			worst = VDivergent
		}
	}
	return worst
}

// ChangeLoopBound sets a new public bound (and matching declared maximum) on
// the subroutine's target loop, re-analyzes only that subroutine, and
// re-verifies only the contexts referencing it. It returns the IDs of the
// re-verified contexts.
func (e *Engine) ChangeLoopBound(subID, newBound int) []int {
	s := e.Subs[subID]
	s.BoundNode.Imm = newBound
	s.BoundNode.MaxBound = newBound
	s.Ver++

	e.LastReverifiedSubs = []int{subID}
	e.subVerd[subID] = Analyze(s.Prog)

	var affected []int
	for i, c := range e.Contexts {
		for _, id := range c.SubIDs {
			if id == subID {
				e.ctxVerd[i] = e.fold(i)
				affected = append(affected, i)
				break
			}
		}
	}
	e.LastReverifiedCtxs = affected
	return affected
}

// CtxVerdict exposes a context's current verdict (tests and demo).
func (e *Engine) CtxVerdict(ctxID int) VKind { return e.ctxVerd[ctxID] }

// SubVerdict exposes a subroutine's current verdict (tests and demo).
func (e *Engine) SubVerdict(subID int) Verdict { return e.subVerd[subID] }
