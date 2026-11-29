#!/usr/bin/env python3
# W32-P43: extract the 62 unknowns and 41 hypotheses of the W5-P1b certificate statement and emit
# the Prop `CstarSys K` (their conjunction, existentially quantified) and `cstarSys_false`.
import re, sys
S = open(sys.argv[1]).read()
vars_ = re.search(r'\(\s*(p_0_0[^:]*):\s*K\)', S).group(1).split()
hyps = re.findall(r'^    \((h\d+) : (\(.*\) = 0)\)$', S, re.M)
assert len(vars_) == 62 and len(hyps) == 41, (len(vars_), len(hyps))
conj = ' ∧\n    '.join(h[1] for h in hyps)
print('''/-- the normalised truncated C* system of W5-P1b (41 equations, 62 unknowns, as printed in the
certificate statement; P-a normalisation substituted, μ = 1) has a solution in `K` -/
def CstarSys (K : Type*) [Field K] : Prop :=
  ∃ %s : K,
    %s

/-- the W5-P1b certificate, as a statement about `CstarSys` -/
theorem cstarSys_false (K : Type*) [Field K] [CharZero K] : ¬ CstarSys K := by
  rintro ⟨%s, %s⟩
  exact W5.W5P1b_cstar_truncated_inconsistent %s %s
''' % (' '.join(vars_), conj, ', '.join(vars_), ', '.join(h[0] for h in hyps), ' '.join(vars_), ' '.join(h[0] for h in hyps)))
