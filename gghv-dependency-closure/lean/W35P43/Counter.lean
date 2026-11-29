/-
W35-P43 — counter-pairs for [GGV1] Prop 2.1(2) (polynomial case): each hypothesis of `prop21_2b`
is needed.  Each witness satisfies every hypothesis but one, and the common-power conclusion
`Concl` FAILS (kernel).  FRESH CODE.
* char 0   : over `ZMod 2`, `P = x`, `Q = y²` (weights (1,1), τ = 1, μ = 2): `[x,y²] = 2y = 0`.
* (τ,μ)≠0  : over ℚ, weights (1,−1), `P = xy`, `Q = 1 + xy` (τ = μ = 0)  (PS-W34-1's pair).
* homog.   : over ℚ, `P = x`, `Q = x + x²` (`[P,Q] = 0`; Q not homogeneous for any weight with ρ ≠ 0).
* [P,Q]=0  : over ℚ, weights (1,1), `P = x`, `Q = y`.
* P ≠ 0    : over ℚ, `P = 0` (homogeneous of every degree, take τ = 1), `Q = x`.
-/
import W35P43.Prop21

set_option autoImplicit false

namespace W35P43
open W32P43 W34P43 MvPolynomial

theorem homD_X {K : Type} [Field K] (ρ σ : ℤ) (i : Fin 2) :
    HomD K ρ σ ((![ρ, σ] : Fin 2 → ℤ) i) (X i) :=
  (homD_iff _ _ _ _).mpr (isWeightedHomogeneous_X (R := K) _ i)

/-- **char 0 is needed** (kernel). -/
theorem cw_char :
    HomD (ZMod 2) 1 1 1 (X 0) ∧ HomD (ZMod 2) 1 1 2 (X 1 ^ 2) ∧
      (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 ∧ (X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 ∧
      Jac (ZMod 2) (X 0) (X 1 ^ 2) = 0 ∧ ¬ Concl (ZMod 2) (X 0) (X 1 ^ 2) := by
  have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)) 2]
    rw [show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  refine ⟨homD_X 1 1 0, ?_, ?_, ?_, ?_, ?_⟩
  · have := (homD_iff (K := ZMod 2) 1 1 1 (X 1)).mp (homD_X 1 1 1)
    exact (homD_iff _ _ _ _).mpr (by simpa using this.pow 2)
  · intro h
    have := congrArg (eval ![(1 : ZMod 2), 0]) h
    simp at this
  · intro h
    have := congrArg (eval ![(0 : ZMod 2), 1]) h
    simp at this
  · simp only [Jac, pderiv_X_self, pderiv_pow, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp [h2]
  · apply not_concl _ _ ![1, 0] ![0, 0] <;> simp

/-- **(τ,μ) ≠ (0,0) is needed** (kernel; PS-W34-1's pair at weight (1,−1)). -/
theorem cw_deg00 :
    HomD ℚ 1 (-1) 0 (X 0 * X 1) ∧ HomD ℚ 1 (-1) 0 (1 + X 0 * X 1) ∧
      (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧ (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      Jac ℚ (X 0 * X 1) (1 + X 0 * X 1) = 0 ∧ ¬ Concl ℚ (X 0 * X 1) (1 + X 0 * X 1) := by
  have hxy : IsWeightedHomogeneous (![1, -1] : Fin 2 → ℤ) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 0 :=
    W14Z.hom_congr ((isWeightedHomogeneous_X (R := ℚ) _ 0).mul (isWeightedHomogeneous_X (R := ℚ) _ 1)) (by simp)
  refine ⟨(homD_iff _ _ _ _).mpr hxy, (homD_iff _ _ _ _).mpr
    (W14Z.hom_congr ((isWeightedHomogeneous_one (R := ℚ) _).add hxy) rfl), ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (eval ![(1 : ℚ), 1]) h
    simp at this
  · intro h
    have := congrArg (eval ![(0 : ℚ), 0]) h
    simp at this
  · simp [Jac, pderiv_X]
    ring
  · apply not_concl _ _ ![1, -1] ![0, 0] <;> norm_num

/-- **homogeneity is needed** (kernel). -/
theorem cw_hom :
    (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧ (X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      Jac ℚ (X 0) (X 0 + X 0 ^ 2) = 0 ∧ ¬ Concl ℚ (X 0) (X 0 + X 0 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (eval ![(1 : ℚ), 0]) h
    simp at this
  · intro h
    have := congrArg (eval ![(1 : ℚ), 0]) h
    norm_num at this
  · simp [Jac, pderiv_X]
  · apply not_concl _ _ ![-1, 0] ![0, 0] <;> norm_num

/-- **[P,Q] = 0 is needed** (kernel). -/
theorem cw_bracket :
    HomD ℚ 1 1 1 (X 0) ∧ HomD ℚ 1 1 1 (X 1) ∧ (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      (X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧ Jac ℚ (X 0) (X 1) = 1 ∧ ¬ Concl ℚ (X 0) (X 1) := by
  refine ⟨homD_X 1 1 0, homD_X 1 1 1, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (eval ![(1 : ℚ), 0]) h
    simp at this
  · intro h
    have := congrArg (eval ![(0 : ℚ), 1]) h
    simp at this
  · simp [Jac, pderiv_X]
  · apply not_concl _ _ ![1, 0] ![0, 0] <;> simp

/-- **P ≠ 0 is needed** (kernel): `0` is homogeneous of degree 1, `Q = x`, `[0,x] = 0`. -/
theorem cw_nonzero :
    HomD ℚ 1 1 1 (0 : MvPolynomial (Fin 2) ℚ) ∧ HomD ℚ 1 1 1 (X 0) ∧
      Jac ℚ 0 (X 0) = 0 ∧ ¬ Concl ℚ 0 (X 0) := by
  refine ⟨fun m hm => by simp at hm, homD_X 1 1 0, by simp [Jac], ?_⟩
  intro h
  exact not_concl _ _ ![1, 0] ![0, 0] (by simp) (by simp) (by simp) (concl_symm h)

/-- **Prop 2.1(2) fails without char 0** (kernel; quantified form). -/
theorem prop21_needs_charZero :
    ¬ ∀ (ρ σ τ μ : ℤ) (P Q : MvPolynomial (Fin 2) (ZMod 2)), HomD (ZMod 2) ρ σ τ P →
      HomD (ZMod 2) ρ σ μ Q → P ≠ 0 → Q ≠ 0 → Jac (ZMod 2) P Q = 0 → (τ, μ) ≠ (0, 0) →
      Concl (ZMod 2) P Q := by
  intro H
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cw_char
  exact h6 (H 1 1 1 2 _ _ h1 h2 h3 h4 h5 (by decide))

/-- **Prop 2.1(2) fails without (τ,μ) ≠ (0,0)** (kernel; quantified form, char 0). -/
theorem prop21_needs_deg :
    ¬ ∀ (ρ σ τ μ : ℤ) (P Q : MvPolynomial (Fin 2) ℚ), HomD ℚ ρ σ τ P → HomD ℚ ρ σ μ Q →
      P ≠ 0 → Q ≠ 0 → Jac ℚ P Q = 0 → Concl ℚ P Q := by
  intro H
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cw_deg00
  exact h6 (H 1 (-1) 0 0 _ _ h1 h2 h3 h4 h5)

/-- non-vacuity of `prop21_2b`: its hypotheses hold for `ℚ`, weights (1,1), `P = x`, `Q = x²`. -/
theorem prop21_nonvacuous :
    HomD ℚ 1 1 1 (X 0) ∧ HomD ℚ 1 1 2 (X 0 ^ 2) ∧ (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧ Jac ℚ (X 0) (X 0 ^ 2) = 0 ∧
      ((1 : ℤ), (2 : ℤ)) ≠ (0, 0) := by
  refine ⟨homD_X 1 1 0, ?_, ?_, ?_, ?_, by decide⟩
  · have := (homD_iff (K := ℚ) 1 1 1 (X 0)).mp (homD_X 1 1 0)
    exact (homD_iff _ _ _ _).mpr (by simpa using this.pow 2)
  · intro h
    have := congrArg (eval ![(1 : ℚ), 0]) h
    simp at this
  · intro h
    have := congrArg (eval ![(1 : ℚ), 0]) h
    simp at this
  · simp [Jac, pderiv_X]

end W35P43
