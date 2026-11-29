-- W33-P43b PLANT PF (false agreement statement): OWN embedding at index 2 claimed equal to
-- Cureton's `toHahn` at index 1, with the SAME tactic script as the true `agree_toHahn`.
-- Expected: EXIT≠0, and the main file proves the refutation `W33P43b.Agree.false_agreement_refuted`.
import W33P43b.Agree
open W33P43b.Own
theorem w33p43b_pf (K : Type*) [Field K] :
    lhom K 2 (by norm_num) = LaurentSeries.toHahn K 1 := by
  refine RingHom.ext fun a => ?_
  show HahnSeries.embDomain _ a = HahnSeries.embDomain _ a
  congr 1
  ext k
  show expo 2 k = (k : ℚ) / ((1 : ℕ) : ℚ)
  rw [expo_apply, div_eq_mul_inv]
#print axioms w33p43b_pf
