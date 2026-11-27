// Package main implements an offline, fully synthetic audit of whether two
// fictional authentication-check flows can terminate early (observable through
// public step counts) because of differing sensitive state, while the public
// input length stays the same.
//
// The auditor never touches any real authentication function. It only:
//   - interprets synthetic instructions (a tiny abstract ISA defined here),
//   - propagates secrecy labels (public / secret taint) through registers,
//   - counts public steps, including declared allowed-latency operations.
//
// Inputs declare bounded loops, public groupings (public input lengths) and
// allowed-latency operations. States of equal public length are paired
// item-by-item across the success / failure / reject paths. When an upper
// bound on public steps cannot be proven, the audit explicitly defers (暂缓).
package main

import (
	"fmt"
	"strings"
)

// Label is the secrecy label of a register value.
type Label int

const (
	LPublic Label = iota // derived only from public input and constants
	LSecret              // derived (even partially) from sensitive state
)

// Kind is the synthetic instruction opcode.
type Kind int

const (
	KConst  Kind = iota // Dst = Imm                      (public, cost 1)
	KPublic             // Dst = publicInput[Imm]         (public, cost 1)
	KSecret             // Dst = secretFlag[SecIdx]       (secret, cost 1)
	KMix                // Dst = reg[A] + reg[B]          (label join, cost 1)
	KDelay              // allowed-latency op, declared public cost Imm
	KBranch             // if reg[Cond] != 0 then Then else Else (cost 1)
	KLoop               // bounded loop over Body (bound eval costs 1)
	KRet                // return code Imm: 0 success, 1 failure, 2 reject (cost 1)
)

func (k Kind) String() string {
	switch k {
	case KConst:
		return "CONST"
	case KPublic:
		return "PUBLIC"
	case KSecret:
		return "SECRET"
	case KMix:
		return "MIX"
	case KDelay:
		return "DELAY"
	case KBranch:
		return "BRANCH"
	case KLoop:
		return "LOOP"
	case KRet:
		return "RET"
	}
	return "?"
}

// Node is one synthetic instruction. IDs are abstract instruction numbers,
// assigned in preorder by Program.AssignIDs.
type Node struct {
	ID       int
	Kind     Kind
	Dst      int    // destination register (KConst/KPublic/KSecret/KMix)
	A, B     int    // source registers (KMix)
	Imm      int    // constant / public index / delay cost / loop bound / return code
	SecIdx   int    // secret flag index (KSecret)
	Cond     int    // condition register (KBranch)
	BoundReg int    // loop bound register, -1 means use Imm (KLoop)
	MaxBound int    // declared public upper bound for the loop count, -1 = none (KLoop)
	Then     []*Node // KBranch
	Else     []*Node // KBranch
	Body     []*Node // KLoop
}

// Program is a synthetic subroutine plus the audit parameters.
type Program struct {
	Name       string
	NumRegs    int
	NumSecrets int   // number of sensitive flags (the "sensitive state")
	PubLens    []int // public groupings: public input lengths to audit
	Roots      []*Node
}

// AssignIDs numbers every instruction in preorder; the number is stable for a
// given program text and is what divergence reports refer to.
func (p *Program) AssignIDs() {
	next := 0
	var walk func(ns []*Node)
	walk = func(ns []*Node) {
		for _, n := range ns {
			n.ID = next
			next++
			walk(n.Then)
			walk(n.Else)
			walk(n.Body)
		}
	}
	walk(p.Roots)
}

// --- builders -------------------------------------------------------------

func Const(dst, v int) *Node { return &Node{Kind: KConst, Dst: dst, Imm: v, BoundReg: -1, MaxBound: -1} }
func Pub(dst, idx int) *Node { return &Node{Kind: KPublic, Dst: dst, Imm: idx, BoundReg: -1, MaxBound: -1} }
func Sec(dst, flag int) *Node {
	return &Node{Kind: KSecret, Dst: dst, SecIdx: flag, BoundReg: -1, MaxBound: -1}
}
func Mix(dst, a, b int) *Node { return &Node{Kind: KMix, Dst: dst, A: a, B: b, BoundReg: -1, MaxBound: -1} }
func Delay(cost int) *Node    { return &Node{Kind: KDelay, Imm: cost, BoundReg: -1, MaxBound: -1} }
func Branch(cond int, then, els []*Node) *Node {
	return &Node{Kind: KBranch, Cond: cond, Then: then, Else: els, BoundReg: -1, MaxBound: -1}
}
func LoopImm(bound, maxBound int, body []*Node) *Node {
	return &Node{Kind: KLoop, Imm: bound, BoundReg: -1, MaxBound: maxBound, Body: body}
}
func LoopReg(boundReg, maxBound int, body []*Node) *Node {
	return &Node{Kind: KLoop, BoundReg: boundReg, MaxBound: maxBound, Body: body}
}
func Ret(code int) *Node { return &Node{Kind: KRet, Imm: code, BoundReg: -1, MaxBound: -1} }

// Dump renders the program with abstract instruction numbers, for reports and
// test failures.
func (p *Program) Dump() string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "program %s (regs=%d secrets=%d publens=%v)\n", p.Name, p.NumRegs, p.NumSecrets, p.PubLens)
	var walk func(ns []*Node, ind string)
	walk = func(ns []*Node, ind string) {
		for _, n := range ns {
			fmt.Fprintf(&sb, "%s#%d %s\n", ind, n.ID, nodeStr(n))
			walk(n.Then, ind+"  then| ")
			walk(n.Else, ind+"  else| ")
			walk(n.Body, ind+"  body| ")
		}
	}
	walk(p.Roots, "")
	return sb.String()
}

func nodeStr(n *Node) string {
	switch n.Kind {
	case KConst:
		return fmt.Sprintf("CONST  r%d = %d", n.Dst, n.Imm)
	case KPublic:
		return fmt.Sprintf("PUBLIC r%d = pub[%d]", n.Dst, n.Imm)
	case KSecret:
		return fmt.Sprintf("SECRET r%d = sec[%d]", n.Dst, n.SecIdx)
	case KMix:
		return fmt.Sprintf("MIX    r%d = r%d + r%d", n.Dst, n.A, n.B)
	case KDelay:
		return fmt.Sprintf("DELAY  cost=%d", n.Imm)
	case KBranch:
		return fmt.Sprintf("BRANCH if r%d != 0", n.Cond)
	case KLoop:
		if n.BoundReg >= 0 {
			return fmt.Sprintf("LOOP   count=r%d maxbound=%d", n.BoundReg, n.MaxBound)
		}
		return fmt.Sprintf("LOOP   count=%d maxbound=%d", n.Imm, n.MaxBound)
	case KRet:
		return fmt.Sprintf("RET    code=%d", n.Imm)
	}
	return "?"
}
