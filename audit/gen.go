package main

import (
	"fmt"
	"math/rand"
)

// builder assembles random synthetic programs. All randomness flows from a
// caller-supplied *rand.Rand, so a fixed seed reproduces a fixed corpus.
type builder struct {
	r       *rand.Rand
	p       *Program
	defined []int // registers known to hold a value
	nextReg int
}

func (b *builder) fresh() int {
	reg := b.nextReg % b.p.NumRegs
	b.nextReg++
	return reg
}

func (b *builder) pick() int { return b.defined[b.r.Intn(len(b.defined))] }

// genProgram builds one random short program: bounded loops (public or
// secret-derived bounds, occasionally without a declared maximum so the
// deferral path is exercised — such loops are only emitted at root level so
// the runtime reference observes them too), public groupings {1,2}, and
// allowed-latency DELAY operations.
func genProgram(r *rand.Rand, name string) *Program {
	p := &Program{
		Name:       name,
		NumRegs:    8,
		NumSecrets: 2 + r.Intn(2), // 2..3 sensitive flags
		PubLens:    []int{1, 2},
	}
	b := &builder{r: r, p: p}
	roots := b.genList(0, 3+r.Intn(4))
	if r.Intn(2) == 0 {
		roots = append(roots, Ret(r.Intn(3))) // success / failure / reject
	}
	p.Roots = roots
	p.AssignIDs()
	return p
}

func (b *builder) genList(depth, n int) []*Node {
	var out []*Node
	for i := 0; i < n; i++ {
		out = append(out, b.genNode(depth)...)
	}
	return out
}

func (b *builder) genNode(depth int) []*Node {
	choice := b.r.Intn(10)
	switch {
	case choice <= 2: // register write: constant, public input, or secret flag
		d := b.fresh()
		var n *Node
		switch b.r.Intn(3) {
		case 0:
			n = Const(d, b.r.Intn(4))
		case 1:
			n = Pub(d, b.r.Intn(2))
		default:
			n = Sec(d, b.r.Intn(b.p.NumSecrets))
		}
		b.defined = append(b.defined, d)
		return []*Node{n}
	case choice == 3 && len(b.defined) >= 2:
		d := b.fresh()
		n := Mix(d, b.pick(), b.pick())
		b.defined = append(b.defined, d)
		return []*Node{n}
	case choice == 4:
		return []*Node{Delay(1 + b.r.Intn(3))}
	case choice == 5 && depth == 0 && len(b.defined) >= 1: // branch (arms may merge or return early)
		cond := b.pick()
		then := b.genList(depth+1, 1+b.r.Intn(2))
		els := b.genList(depth+1, 1+b.r.Intn(2))
		if b.r.Intn(4) == 0 { // conditional early return on one arm
			if b.r.Intn(2) == 0 {
				then = append(then, Ret(b.r.Intn(3)))
			} else {
				els = append(els, Ret(b.r.Intn(3)))
			}
		}
		return []*Node{Branch(cond, then, els)}
	case choice == 6 && depth == 0: // bounded loop
		if b.r.Intn(4) == 0 {
			// Secret-derived bound: count = base + secretBit, so the declared
			// public maximum base+1 is always a valid upper bound...
			sr, br, mr := b.fresh(), b.fresh(), b.fresh()
			base := b.r.Intn(3)
			prep := []*Node{
				Sec(sr, b.r.Intn(b.p.NumSecrets)),
				Const(br, base),
				Mix(mr, br, sr),
			}
			b.defined = append(b.defined, sr, br, mr)
			maxBound := base + 1
			if b.r.Intn(8) == 0 {
				maxBound = -1 // ...except when the declaration is missing: deferral case
			}
			return append(prep, LoopReg(mr, maxBound, b.genBody()))
		}
		bound := b.r.Intn(4) // 0..3; 0 gives an empty loop
		return []*Node{LoopImm(bound, bound, b.genBody())}
	default:
		return []*Node{Delay(1)}
	}
}

func (b *builder) genBody() []*Node {
	switch b.r.Intn(3) {
	case 0:
		return nil // empty body
	case 1:
		return []*Node{Delay(1 + b.r.Intn(2))}
	default:
		if len(b.defined) >= 2 {
			return []*Node{Mix(b.fresh(), b.pick(), b.pick())}
		}
		return []*Node{Delay(1)}
	}
}

// genCorpus builds n short programs for the analyzer/reference agreement test.
func genCorpus(seed int64, n int) []*Program {
	r := rand.New(rand.NewSource(seed))
	out := make([]*Program, n)
	for i := range out {
		out[i] = genProgram(r, fmt.Sprintf("corpus-%03d", i))
	}
	return out
}

// findImmLoop returns the first loop with an immediate (public) bound.
func findImmLoop(ns []*Node) *Node {
	for _, n := range ns {
		if n.Kind == KLoop && n.BoundReg < 0 {
			return n
		}
		if m := findImmLoop(n.Then); m != nil {
			return m
		}
		if m := findImmLoop(n.Else); m != nil {
			return m
		}
		if m := findImmLoop(n.Body); m != nil {
			return m
		}
	}
	return nil
}

// genSubs builds n synthetic subroutines from a fixed seed, each guaranteed to
// contain at least one immediate-bounded loop whose bound can later be bumped
// by the incremental re-verification test.
func genSubs(seed int64, n int) []*Sub {
	r := rand.New(rand.NewSource(seed))
	subs := make([]*Sub, n)
	for i := range subs {
		p := genProgram(r, fmt.Sprintf("sub%04d", i))
		loop := findImmLoop(p.Roots)
		if loop == nil {
			loop = LoopImm(1, 1, []*Node{Delay(1)})
			p.Roots = append(p.Roots, loop)
			p.AssignIDs()
		}
		subs[i] = &Sub{ID: i, Prog: p, BoundNode: loop}
	}
	return subs
}

// genContexts builds verification contexts, each referencing 1..4 distinct
// subroutines.
func genContexts(r *rand.Rand, n, numSubs int) []*Context {
	ctxs := make([]*Context, n)
	for i := range ctxs {
		k := 1 + r.Intn(4)
		if k > numSubs {
			k = numSubs
		}
		seen := map[int]bool{}
		var ids []int
		for len(ids) < k {
			id := r.Intn(numSubs)
			if !seen[id] {
				seen[id] = true
				ids = append(ids, id)
			}
		}
		ctxs[i] = &Context{ID: i, SubIDs: ids}
	}
	return ctxs
}
