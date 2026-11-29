/-
W35-P43 — edge-case kernel test of the carried premise `Root2b` (F-605) and the base-change step.
FRESH CODE (the instance and its `jac_eq` proof script follow W34-V1 `V1P43/Wit.lean`, re-typed here
in namespace `W35P43`; W34-V1's file is not imported).
* `root2b_false_rat` : `¬ Root2b ℚ`.  On W34-V1's instance (ρ,σ) = (2,−3), R = x(1+x³y²)²,
  G = −x²y(1+x³y²)(x³y²+3)/3, [G,R] = R², `dh R = (1+z²)²` has NO rational root, so the premise
  stated over ℚ is false (although `FinDirData 2 (-3) 1 0 7 4` holds, ϑ = 2, t' = 1).  The paper's
  "linear factor z − λ" step needs an algebraically closed field.
* `wit_map`, `finDir312_of_map` : `FinDir312 L ⇒ FinDir312 K` for any ring hom `K →+* L` of fields.
* `finDir312_of_root_ext` : `Root2b L ∧ Case3 L ⇒ FinDir312 K` (K, L char 0, `K →+* L`), to be used
  with `L = AlgebraicClosure K`.
-/
import W35P43.Step
import W35P43.CZ

set_option autoImplicit false

namespace W35P43
open MvPolynomial W32P43 W33P43 W34P43

noncomputable abbrev mo (a b : ℕ) (c : ℚ) : MvPolynomial (Fin 2) ℚ :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

noncomputable def R0 : MvPolynomial (Fin 2) ℚ := mo 1 0 1 + mo 4 2 2 + mo 7 4 1
noncomputable def G0 : MvPolynomial (Fin 2) ℚ := mo 2 1 (-1) + mo 5 3 (-4/3) + mo 8 5 (-1/3)

theorem mo_eq (a b : ℕ) (c : ℚ) : mo a b c = C c * X 0 ^ a * X 1 ^ b := by
  simp only [mo, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]; simp

theorem homD_mo {ρ σ d : ℤ} (a b : ℕ) (c : ℚ) (h : ρ * (a : ℤ) + σ * (b : ℤ) = d) :
    HomD ℚ ρ σ d (mo a b c) := by
  intro m hm
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; simpa using h

theorem homD_add {ρ σ d : ℤ} {A B : MvPolynomial (Fin 2) ℚ} (hA : HomD ℚ ρ σ d A)
    (hB : HomD ℚ ρ σ d B) : HomD ℚ ρ σ d (A + B) := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hA m h
  · exact hB m h

theorem jac_eq0 : Jac ℚ G0 R0 = R0 ^ 2 := by
  have hc : C (3 : ℚ)⁻¹ * 3 = (1 : MvPolynomial (Fin 2) ℚ) := by
    rw [← map_ofNat C 3, ← map_mul]; norm_num
  have e1 : (C (-4/3 : ℚ) : MvPolynomial (Fin 2) ℚ) = C (3 : ℚ)⁻¹ * (-4) := by
    rw [show (-4/3 : ℚ) = (3 : ℚ)⁻¹ * (-4) by norm_num, map_mul, map_neg, map_ofNat]
  have e2 : (C (-1/3 : ℚ) : MvPolynomial (Fin 2) ℚ) = C (3 : ℚ)⁻¹ * (-1) := by
    rw [show (-1/3 : ℚ) = (3 : ℚ)⁻¹ * (-1) by norm_num, map_mul, map_neg, map_one]
  have e3 : C (-1 : ℚ) = (-1 : MvPolynomial (Fin 2) ℚ) := by rw [map_neg, map_one]
  have e4 : C (2 : ℚ) = (2 : MvPolynomial (Fin 2) ℚ) := map_ofNat C 2
  have e5 : C (1 : ℚ) = (1 : MvPolynomial (Fin 2) ℚ) := map_one C
  have dn : ∀ (i : Fin 2) (n : ℕ) [n.AtLeastTwo],
      pderiv i (OfNat.ofNat n : MvPolynomial (Fin 2) ℚ) = 0 := by
    intro i n _; rw [← map_ofNat C n]; exact pderiv_C
  simp only [Jac, G0, R0, mo_eq, e1, e2, e3, e4, e5]
  simp only [map_add, map_mul, map_neg, map_one, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, pderiv_C, smul_eq_mul, Pi.single_apply, dn]
  simp only [Fin.isValue, ite_true, ite_false, one_ne_zero, zero_ne_one, Fin.one_eq_zero_iff,
    Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    Derivation.map_one_eq_zero, map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (X 0 + 2 * X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 7 * X 1 ^ 4 : MvPolynomial (Fin 2) ℚ) ^ 2 * hc
    - (X 0 ^ 2 - X 0 ^ 8 * X 1 ^ 4 : MvPolynomial (Fin 2) ℚ) * hc

theorem supp_R0 : ∀ m ∈ R0.support, m = Finsupp.single 0 1 + Finsupp.single 1 0 ∨
    m = Finsupp.single 0 4 + Finsupp.single 1 2 ∨ m = Finsupp.single 0 7 + Finsupp.single 1 4 := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · rcases Finset.mem_union.mp (support_add h) with h | h
    · left; simpa using support_monomial_subset h
    · right; left; simpa using support_monomial_subset h
  · right; right; simpa using support_monomial_subset h

theorem coeff_R0 (a b : ℕ) (c : ℚ) (hc : c ≠ 0)
    (hR : R0.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = c) :
    Finsupp.single 0 a + Finsupp.single 1 b ∈ R0.support := by
  rw [mem_support_iff, hR]; exact hc

theorem stEn_R0 : StEn ℚ R0 (1, 0) (7, 4) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 0, coeff_R0 1 0 1 one_ne_zero ?_, by simp⟩
    simp [R0, mo, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  · refine ⟨Finsupp.single 0 7 + Finsupp.single 1 4, coeff_R0 7 4 1 one_ne_zero ?_, by simp⟩
    simp [R0, mo, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  · intro m hm
    rcases supp_R0 m hm with rfl | rfl | rfl <;> simp

/-- `dh R0 = 1 + 2z² + z⁴` evaluates to `(1+λ²)² ≠ 0` at every rational `λ`. -/
theorem dh_R0_eval (l : ℚ) : (dh R0).eval l ≠ 0 := by
  simp only [R0, mo_eq, map_add, map_mul, map_pow, dh_C, dh_X0, dh_X1, one_pow, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, pow_zero]
  nlinarith [sq_nonneg l, sq_nonneg (l ^ 2)]

/-- **edge-case test (F-605): `Root2b` over ℚ is FALSE** (kernel). -/
theorem root2b_false_rat : ¬ Root2b ℚ := by
  intro H
  have hR : HomD ℚ 2 (-3) 2 R0 :=
    homD_add (homD_add (homD_mo 1 0 1 (by norm_num)) (homD_mo 4 2 2 (by norm_num)))
      (homD_mo 7 4 1 (by norm_num))
  have hG : HomD ℚ 2 (-3) 1 G0 :=
    homD_add (homD_add (homD_mo 2 1 (-1) (by norm_num)) (homD_mo 5 3 (-4/3) (by norm_num)))
      (homD_mo 8 5 (-1/3) (by norm_num))
  obtain ⟨l, hs, -⟩ := H 2 (-3) 1 0 7 4 2 1 R0 G0 2 ⟨by decide, by norm_num, by norm_num⟩
    (by norm_num) hR hG stEn_R0 (by decide) jac_eq0 (by norm_num) (by norm_num)
  rw [Polynomial.rootMultiplicity_eq_zero (dh_R0_eval l)] at hs
  exact lt_irrefl 0 hs

/-- ... while the conclusion of `FinDir312` holds at that instance (ϑ = 2, t' = 1). -/
theorem findirData_R0 : FinDirData 2 (-3) 1 0 7 4 :=
  ⟨2, 1, by norm_num, by norm_num, by norm_num, Or.inl (by decide)⟩

/-! ## Base change -/

/-- a witness over `K` maps to a witness over `L` (any ring hom of fields). -/
theorem wit_map {K L : Type} [Field K] [Field L] (f : K →+* L) {ρ σ : ℤ} {st en : ℤ × ℤ}
    (h : Wit K ρ σ st en) : Wit L ρ σ st en := by
  obtain ⟨R, G, d, e, i, hi, hR, hG, hse, hne, hJ⟩ := h
  have hsR : (map f R).support = R.support := support_map_of_injective R f.injective
  have hsG : (map f G).support = G.support := support_map_of_injective G f.injective
  refine ⟨map f R, map f G, d, e, i, hi, ?_, ?_, ?_, hne, ?_⟩
  · intro m hm; rw [hsR] at hm; exact hR m hm
  · intro m hm; rw [hsG] at hm; exact hG m hm
  · obtain ⟨h1, h2, h3⟩ := hse
    refine ⟨?_, ?_, ?_⟩
    · rw [hsR]; exact h1
    · rw [hsR]; exact h2
    · rw [hsR]; exact h3
  · have : Jac L (map f G) (map f R) = map f (Jac K G R) := by
      simp only [Jac, map_sub, map_mul, pderiv_map]
    rw [this, hJ, map_pow]

/-- `FinDir312` descends along any ring hom of fields `K →+* L` (kernel). -/
theorem finDir312_of_map {K L : Type} [Field K] [Field L] (f : K →+* L) (h : FinDir312 L) :
    FinDir312 K :=
  fun ρ σ α β α' β' hd hw hu h12 => h ρ σ α β α' β' hd (wit_map f hw) hu h12

/-- **`FinDir312` reduced to the paper's hand steps over an extension field** (kernel):
`Root2b L ∧ Case3 L ⇒ FinDir312c K` for char-0 `K`, `L`, `K →+* L` (take `L = AlgebraicClosure K`). -/
theorem finDir312_of_root_ext {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (h2 : Root2b L) (h3 : Case3 L) : FinDir312c K :=
  finDir312_of_map f (finDir312_of_root h2 h3)

end W35P43
