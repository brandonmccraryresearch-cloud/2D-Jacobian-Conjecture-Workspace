/-
W35-P43 — FinStep polynomial half, [GGV2] (arXiv:1605.09430) Prop "finitas direcciones"
(`\label{finitas direcciones}`, proof TeX l.744–795), at l = 1.  FRESH CODE.
* (2a) dehomogenisation: `dh : K[x,y] → K[z]`, x ↦ 1, y ↦ z.  For (ρ,σ)-homogeneous `R`, `G`
  (degrees u, v) with `[G,R] = Rⁱ`, `dh` turns the bracket equation into the hypothesis `heq` of
  `W34P43.mult_eq`: `v·g·r' − u·r·g' = ρ·rⁱ` (`r = dh R`, `g = dh G`), over ANY field
  (Euler relation + `dh ∘ ∂_y = d/dz ∘ dh`).  `dh R ≠ 0` for `R ≠ 0` homogeneous, `ρ ≠ 0`.
* (2c) gap / expand bound: `mult_λ(q(z^g)) = mult_{λ^g}(q)` for `λ ≠ 0`, char 0, so
  `s ≤ deg q = deg(q(z^g))/g` (paper l.787–795, Remark "multiplicidad de la potencia").
-/
import W34P43.Mult
import W34P43.Paper

set_option autoImplicit false

namespace W35P43
open W32P43 W34P43

section Dehom
variable {K : Type*} [Field K]

/-- dehomogenisation `x ↦ 1`, `y ↦ z`. -/
noncomputable def dh : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial K)

theorem dh_X0 : dh (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [dh]

theorem dh_X1 : dh (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = Polynomial.X := by simp [dh]

theorem dh_C (c : K) : dh (MvPolynomial.C c : MvPolynomial (Fin 2) K) = Polynomial.C c := by
  simp [dh, Polynomial.algebraMap_eq]

/-- `dh ∘ ∂_y = d/dz ∘ dh` (any polynomial, no homogeneity). -/
theorem dh_pderiv1 (P : MvPolynomial (Fin 2) K) :
    dh (MvPolynomial.pderiv 1 P) = Polynomial.derivative (dh P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.pderiv_C, dh_C, Polynomial.derivative_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.derivative_add]
  | mul_X p i hp =>
    have hi : dh (MvPolynomial.pderiv 1 (MvPolynomial.X i : MvPolynomial (Fin 2) K)) =
        Polynomial.derivative (dh (MvPolynomial.X i)) := by
      fin_cases i <;> simp [dh, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, hi, map_mul,
      Polynomial.derivative_mul]

/-- `X i · ∂ᵢ` acts on coefficients by multiplication with the exponent `mᵢ`. -/
theorem coeff_X_mul_pderiv (i : Fin 2) (m : Fin 2 →₀ ℕ) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.X i * MvPolynomial.pderiv i P).coeff m = (m i : K) * P.coeff m := by
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with h
  · rw [MvPolynomial.coeff_pderiv]
    have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    have hm : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    rw [hm]
    have : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : K) + 1 = (m i : K) := by
      have : (m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i = m i - 1 := by simp
      rw [this, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    rw [this, mul_comm]
  · have : m i = 0 := Finsupp.notMem_support_iff.mp h
    simp [this]

/-- **Euler relation** for `HomD` (any field): `ρ x ∂ₓP + σ y ∂ᵧP = d·P`. -/
theorem euler {ρ σ d : ℤ} {P : MvPolynomial (Fin 2) K} (hP : HomD K ρ σ d P) :
    MvPolynomial.C (ρ : K) * (MvPolynomial.X 0 * MvPolynomial.pderiv 0 P) +
      MvPolynomial.C (σ : K) * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 P) =
      MvPolynomial.C (d : K) * P := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul, coeff_X_mul_pderiv, coeff_X_mul_pderiv]
  by_cases hm : P.coeff m = 0
  · rw [hm]; ring
  · have := hP m (MvPolynomial.mem_support_iff.mpr hm)
    have hK : (ρ : K) * (m 0 : K) + (σ : K) * (m 1 : K) = (d : K) := by
      rw [← this]; push_cast; ring
    rw [← hK]; ring

/-- `ρ x [G,R] = v G ∂ᵧR − u R ∂ᵧG` for homogeneous `G` (deg v), `R` (deg u). -/
theorem x_bracket {ρ σ u v : ℤ} {R G : MvPolynomial (Fin 2) K} (hR : HomD K ρ σ u R)
    (hG : HomD K ρ σ v G) :
    MvPolynomial.C (ρ : K) * MvPolynomial.X 0 * Jac K G R =
      MvPolynomial.C (v : K) * G * MvPolynomial.pderiv 1 R -
        MvPolynomial.C (u : K) * R * MvPolynomial.pderiv 1 G := by
  have eR := euler hR
  have eG := euler hG
  unfold Jac
  linear_combination (MvPolynomial.pderiv 1 R) * eG - (MvPolynomial.pderiv 1 G) * eR

/-- **(2a) dehomogenisation** (kernel, any field): `[G,R] = Rⁱ` for homogeneous `R`, `G` gives the
hypothesis `heq` of `W34P43.mult_eq` for `r = dh R`, `g = dh G`. -/
theorem dehom_heq {ρ σ u v : ℤ} {R G : MvPolynomial (Fin 2) K} (hR : HomD K ρ σ u R)
    (hG : HomD K ρ σ v G) (i : ℕ) (h : Jac K G R = R ^ i) :
    Polynomial.C (v : K) * dh G * Polynomial.derivative (dh R) -
        Polynomial.C (u : K) * dh R * Polynomial.derivative (dh G) =
      Polynomial.C (ρ : K) * dh R ^ i := by
  have e := congrArg dh (x_bracket hR hG)
  rw [h] at e
  simp only [map_mul, map_sub, map_pow, dh_C, dh_X0, mul_one, dh_pderiv1] at e
  exact e.symm

/-- the coefficient of `zᵇ` in `dh R` is the sum of the coefficients of `R` with y-exponent `b`. -/
theorem coeff_dh (P : MvPolynomial (Fin 2) K) (b : ℕ) :
    (dh P).coeff b = ∑ m ∈ P.support.filter (fun m => m 1 = b), P.coeff m := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [dh, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m 1 = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `dh` is injective on nonzero (ρ,σ)-homogeneous polynomials, `ρ ≠ 0` (kernel). -/
theorem dh_ne_zero {ρ σ d : ℤ} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 2) K} (hP : HomD K ρ σ d P)
    (hP0 : P ≠ 0) : dh P ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hP0
  intro h
  have hc := coeff_dh P (m 1)
  rw [h, Polynomial.coeff_zero, Finset.sum_eq_single m] at hc
  · exact hm hc.symm
  · intro m' hm' hne
    rw [Finset.mem_filter] at hm'
    exfalso
    apply hne
    have e1 := hP m' hm'.1
    have e2 := hP m (MvPolynomial.mem_support_iff.mpr hm)
    have hb : (m' 1 : ℤ) = m 1 := by exact_mod_cast hm'.2
    rw [hb] at e1
    have ha : (m' 0 : ℤ) = m 0 := by
      have : ρ * (m' 0 : ℤ) = ρ * m 0 := by linarith
      exact mul_left_cancel₀ hρ this
    ext j
    fin_cases j
    · exact_mod_cast ha
    · exact_mod_cast hb
  · intro hn
    exfalso
    exact hn (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hm, rfl⟩)

/-- **(2a)+`mult_eq`** (kernel, char 0): for a witness `[G,R] = Rⁱ` with `R`, `G` nonzero
homogeneous, `ρ ≠ 0`, at every root `λ` of `r = dh R` with multiplicities `s` (in r), `t` (in g):
`v s − u t = 0` in `K` or `s + t = s·i + 1` (eq. (eq2), l.752). -/
theorem witness_mult [CharZero K] {ρ σ u v : ℤ} (hρ : ρ ≠ 0) {R G : MvPolynomial (Fin 2) K}
    (hR : HomD K ρ σ u R) (hG : HomD K ρ σ v G) (hR0 : R ≠ 0) (hG0 : G ≠ 0) (i : ℕ)
    (h : Jac K G R = R ^ i) (a : K) (hs : 0 < (dh R).rootMultiplicity a) :
    (v : K) * ((dh R).rootMultiplicity a : K) - (u : K) * ((dh G).rootMultiplicity a : K) = 0 ∨
      (dh R).rootMultiplicity a + (dh G).rootMultiplicity a =
        (dh R).rootMultiplicity a * i + 1 :=
  mult_eq (dh R) (dh G) (u : K) (v : K) (ρ : K) i (by exact_mod_cast hρ) (dh_ne_zero hρ hR hR0)
    (dh_ne_zero hρ hG hG0) (dehom_heq hR hG i h) a hs

end Dehom

section Gap
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- `λ` is a simple root of `X^g − λ^g` (char 0, `λ ≠ 0`, `g ≥ 1`). -/
theorem rootMult_Xpow_sub (g : ℕ) (hg : 0 < g) (l : K) (hl : l ≠ 0) :
    rootMultiplicity l (X ^ g - C (l ^ g)) = 1 := by
  have hne : (X ^ g - C (l ^ g) : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hg _
  have hroot : IsRoot (X ^ g - C (l ^ g) : K[X]) l := by simp [IsRoot]
  have hd := derivative_rootMultiplicity_of_root hroot
  have hder : rootMultiplicity l (derivative (X ^ g - C (l ^ g) : K[X])) = 0 := by
    apply rootMultiplicity_eq_zero
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, IsRoot, eval_mul,
      eval_C, eval_pow, eval_X]
    refine mul_ne_zero ?_ (pow_ne_zero _ hl)
    try simp only [map_natCast, eval_natCast]
    exact_mod_cast hg.ne'
  have hpos : 0 < rootMultiplicity l (X ^ g - C (l ^ g) : K[X]) :=
    (rootMultiplicity_pos hne).mpr hroot
  omega

/-- **(2c) Remark "multiplicidad de la potencia"** (kernel, char 0): for `λ ≠ 0`,
`mult_λ(q(z^g)) = mult_{λ^g}(q)`. -/
theorem rootMult_expand (g : ℕ) (hg : 0 < g) (q : K[X]) (hq : q ≠ 0) (l : K) (hl : l ≠ 0) :
    rootMultiplicity l (expand K g q) = rootMultiplicity (l ^ g) q := by
  obtain ⟨q1, hq1, hq1n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq (l ^ g)
  have hq1a : q1.eval (l ^ g) ≠ 0 := fun h => hq1n (dvd_iff_isRoot.mpr h)
  generalize rootMultiplicity (l ^ g) q = n at hq1 ⊢
  subst hq1
  have hE : expand K g ((X - C (l ^ g)) ^ n * q1) = (X ^ g - C (l ^ g)) ^ n * expand K g q1 := by
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have hne1 : (X ^ g - C (l ^ g) : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hg _
  have hex : ¬ IsRoot (expand K g q1) l := by
    simp only [IsRoot, expand_eval]
    exact hq1a
  have hne2 : expand K g q1 ≠ 0 := fun h => hex (by rw [h]; simp)
  have hpow : ∀ k : ℕ, rootMultiplicity l ((X ^ g - C (l ^ g)) ^ k) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hne1) hne1), ih,
        rootMult_Xpow_sub g hg l hl]
  rw [hE, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hne1) hne2),
    rootMultiplicity_eq_zero hex, add_zero, hpow]

/-- **(2c) gap bound** (kernel, char 0): if `r₁(z) = q(z^g)`, `λ ≠ 0`, then
`s = mult_λ(r₁) ≤ deg r₁ / g` (= `N₁ = ν₁/gap` once `deg r₁ = ν₁`, paper l.795). -/
theorem gap_bound (g : ℕ) (hg : 0 < g) (q : K[X]) (hq : q ≠ 0) (l : K) (hl : l ≠ 0) :
    rootMultiplicity l (expand K g q) ≤ (expand K g q).natDegree / g := by
  rw [rootMult_expand g hg q hq l hl, natDegree_expand, Nat.mul_div_cancel _ hg]
  have hd := natDegree_le_of_dvd (pow_rootMultiplicity_dvd q (l ^ g)) hq
  rwa [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one] at hd
end Gap

end W35P43
