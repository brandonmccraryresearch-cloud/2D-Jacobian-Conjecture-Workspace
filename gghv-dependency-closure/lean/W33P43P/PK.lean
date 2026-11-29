-- W33-P43 PLANT PK (FALSE): keller_top_bracket without the hypothesis p + q ≠ ρ + σ. Must FAIL.
import W33P43.Bracket
open MvPolynomial W32P43 W33P43
theorem pk {K : Type*} [Field K] {w : Fin 2 → ℤ} {Pp Qq A B : MvPolynomial (Fin 2) K} {p q : ℤ} {c : K}
    (hPp : IsWeightedHomogeneous w Pp p) (hQq : IsWeightedHomogeneous w Qq q)
    (hA : WLt w A p) (hB : WLt w B q) (hJ : Jac K (Pp + A) (Qq + B) = C c) :
    Jac K Pp Qq = 0 := by
  obtain ⟨hH, hR⟩ := jac_top hPp hQq hA hB
  ext d
  show (Jac K Pp Qq).coeff d = 0
  by_cases hd : Finsupp.weight w d = p + q - (w 0 + w 1)
  · have hJ' : Jac K Pp Qq = C c - (Jac K (Pp + A) (Qq + B) - Jac K Pp Qq) := by
      rw [hJ]; ring
    rw [hJ', MvPolynomial.coeff_sub, coeff_C]
    have h1 : (Jac K (Pp + A) (Qq + B) - Jac K Pp Qq).coeff d = 0 := by
      by_contra h
      have := hR d h
      omega
    have h2 : d ≠ 0 := by
      rintro rfl
      rw [map_zero] at hd
      omega
    rw [h1, if_neg (Ne.symm h2), sub_zero]
  · exact hH.coeff_eq_zero d hd
