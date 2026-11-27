package main

// Reference is the independent reference auditor. Unlike Analyze it performs
// no static taint reasoning and no pruning: for short programs it enumerates
// every public grouping and every sensitive-flag assignment, and relies only
// on runtime loop observations for deferral. Agreement between Analyze and
// Reference over a generated corpus (merged branches, conditional early
// returns, empty loops, ...) is checked by the test suite.
func Reference(p *Program) Verdict {
	assigns := make([][]bool, 0, 1<<uint(p.NumSecrets))
	for mask := 0; mask < 1<<uint(p.NumSecrets); mask++ {
		s := make([]bool, p.NumSecrets)
		for i := 0; i < p.NumSecrets; i++ {
			if mask>>uint(i)&1 == 1 {
				s[i] = true
			}
		}
		assigns = append(assigns, s)
	}
	return scanProgram(p, assigns)
}
