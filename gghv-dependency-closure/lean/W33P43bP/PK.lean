-- W33-P43b PLANT PK (Cureton constant used in a declared-OWN module).
-- Expected: VIOLATION (import) and constant detector CURETON ≥ 1 for `w33p43b_pk`.
import W33P43b.Own.Puis
import Puiseux
theorem w33p43b_pk (K : Type*) [Field K] {x : HahnSeries ℚ K} (hx : x ∈ PuiseuxSeries.subfield K) :
    ∃ n : ℕ+, ∀ q ∈ x.support, ∃ k : ℤ, q = (k : ℚ) / (n : ℚ) :=
  (PuiseuxSeries.mem_subfield_iff_support K).1 hx
