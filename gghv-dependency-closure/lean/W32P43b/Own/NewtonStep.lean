/-
W32-P43b — OWN-track Newton–Puiseux, part 3 (brief item 1): **the Newton step**.
For `f ∈ (HahnSeries ℚ K)[Y]`, a direction `γ`, a level `μ ≤ ord(aᵢ) + iγ` (all `i`) and `c ∈ K`, put
  `f₁(Y) = x^{-μ} · f(x^γ (c + Y))`   (`newtonSub f γ μ c`).
Then every coefficient of `f₁` is integral, the reduction of `f₁` is `E(c + Y)` where
`E = Σ coeff_{μ - iγ}(aᵢ) Yⁱ` is the edge polynomial at `(γ, μ)`, and hence (when `E ≠ 0`)
the `Y`-order of the reduction of `f₁` is EXACTLY `rootMultiplicity c E`:
coefficients `j < r` have zero constant term and coefficient `r` has nonzero constant term.
FRESH CODE (no Cureton code).
-/
import W32P43b.Own.Hensel

set_option autoImplicit false

namespace W32P43.Own

open Polynomial

variable {K : Type*} [Field K]

/-- `x^{-μ} f(x^γ (c + Y))` -/
noncomputable def newtonSub (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (c : K) :
    Polynomial (HahnSeries ℚ K) :=
  Polynomial.C (HahnSeries.single (-μ) 1) *
    f.comp (Polynomial.C (HahnSeries.single γ 1) * (Polynomial.C (HahnSeries.C c) + X))

/-- the edge polynomial at `(γ, μ)` -/
noncomputable def edge (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) : K[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i ((f.coeff i).coeff (μ - i * γ))

theorem newtonSub_eval (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (c : K) (w : HahnSeries ℚ K) :
    (newtonSub f γ μ c).eval w =
      HahnSeries.single (-μ) 1 * f.eval (HahnSeries.single γ 1 * (HahnSeries.C c + w)) := by
  simp [newtonSub, eval_comp]

/-- the shifted coefficient `x^{-μ} aᵢ x^{iγ}` -/
noncomputable def tcoef (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (i : ℕ) : HahnSeries ℚ K :=
  HahnSeries.single (-μ) 1 * f.coeff i * HahnSeries.single γ 1 ^ i

theorem tcoef_coeff (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (i : ℕ) (q : ℚ) :
    (tcoef f γ μ i).coeff q = (f.coeff i).coeff (q + μ - i * γ) := by
  rw [tcoef, HahnSeries.single_pow, one_pow, mul_comm (HahnSeries.single (-μ) 1), mul_assoc,
    HahnSeries.single_mul_single, one_mul, mul_comm, HahnSeries.coeff_single_mul, one_mul]
  congr 1
  rw [nsmul_eq_mul]; ring

theorem newtonSub_eq (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (c : K) :
    newtonSub f γ μ c = ∑ i ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (tcoef f γ μ i) * (X + Polynomial.C (HahnSeries.C c)) ^ i := by
  rw [newtonSub, comp, eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tcoef, mul_pow, add_comm (Polynomial.C (HahnSeries.C c)) X]
  simp only [map_mul, map_pow]
  ring

theorem newtonSub_coeff (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (c : K) (j : ℕ) :
    (newtonSub f γ μ c).coeff j = ∑ i ∈ Finset.range (f.natDegree + 1),
      tcoef f γ μ i * HahnSeries.C (c ^ (i - j) * (i.choose j : K)) := by
  rw [newtonSub_eq, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, map_mul, map_pow, map_natCast]

theorem int0_tcoef {f : Polynomial (HahnSeries ℚ K)} {γ μ : ℚ}
    (hμ : ∀ i q, (f.coeff i).coeff q ≠ 0 → μ ≤ q + i * γ) (i : ℕ) : Int0 (tcoef f γ μ i) :=
  fun q h => by
    rw [tcoef_coeff] at h
    have := hμ i _ h
    linarith

/-- **Newton step, integrality**: all coefficients of `f₁` are integral. -/
theorem int0_newtonSub {f : Polynomial (HahnSeries ℚ K)} {γ μ : ℚ}
    (hμ : ∀ i q, (f.coeff i).coeff q ≠ 0 → μ ≤ q + i * γ) (c : K) (j : ℕ) :
    Int0 ((newtonSub f γ μ c).coeff j) := by
  rw [newtonSub_coeff]
  exact Int0.sum _ _ fun i _ => (int0_tcoef hμ i).mul (Int0.C _)

/-- **Newton step, reduction**: `red f₁ = E(Y + c)`. -/
theorem red_newtonSub {f : Polynomial (HahnSeries ℚ K)} {γ μ : ℚ}
    (hμ : ∀ i q, (f.coeff i).coeff q ≠ 0 → μ ≤ q + i * γ) (c : K) :
    red (newtonSub f γ μ c) = (edge f γ μ).comp (X + Polynomial.C c) := by
  ext j
  rw [red_coeff, newtonSub_coeff, HahnSeries.coeff_sum, edge, comp, eval₂_finset_sum,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff0_mul (int0_tcoef hμ i) (Int0.C _), tcoef_coeff, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, eval₂_monomial, coeff_C_mul, coeff_X_add_C_pow]
  congr 1
  ring_nf

theorem comp_X_add_C_ne_zero {p : K[X]} (hp : p ≠ 0) (c : K) : p.comp (X + Polynomial.C c) ≠ 0 := by
  intro h
  apply hp
  have : (p.comp (X + Polynomial.C c)).comp (X - Polynomial.C c) = p := by
    rw [comp_assoc]; simp
  rw [← this, h, zero_comp]

/-- **Newton step, multiplicity (brief item 1).** If the edge polynomial `E` at `(γ, μ)` is nonzero
and `r = rootMultiplicity c E`, then in `f₁ = x^{-μ} f(x^γ(c+Y))` every coefficient is integral, the
coefficients of `Yʲ`, `j < r`, have zero constant term (positive order) and the coefficient of `Yʳ`
has nonzero constant term (order 0): the `Y`-order of the reduction of `f₁` equals the
multiplicity of `c`. -/
theorem newton_step {f : Polynomial (HahnSeries ℚ K)} {γ μ : ℚ}
    (hμ : ∀ i q, (f.coeff i).coeff q ≠ 0 → μ ≤ q + i * γ) (c : K) (hE : edge f γ μ ≠ 0) :
    (∀ j, Int0 ((newtonSub f γ μ c).coeff j)) ∧
    (∀ j < rootMultiplicity c (edge f γ μ), ((newtonSub f γ μ c).coeff j).coeff 0 = 0) ∧
    ((newtonSub f γ μ c).coeff (rootMultiplicity c (edge f γ μ))).coeff 0 ≠ 0 := by
  have hred := red_newtonSub hμ c
  have hne := comp_X_add_C_ne_zero hE c
  rw [rootMultiplicity_eq_natTrailingDegree]
  refine ⟨int0_newtonSub hμ c, fun j hj => ?_, ?_⟩
  · rw [← red_coeff, hred]; exact coeff_eq_zero_of_lt_natTrailingDegree hj
  · rw [← red_coeff, hred]; exact trailingCoeff_nonzero_iff_nonzero.2 hne

/-- `PN` is preserved by the Newton step when `γ, μ ∈ (1/M)ℤ` -/
theorem pn_newtonSub {M : ℕ} {f : Polynomial (HahnSeries ℚ K)} (hf : ∀ i, PN M (f.coeff i))
    {γ μ : ℚ} (hγ : ∃ k : ℤ, γ = k / M) (hμ : ∃ k : ℤ, μ = k / M) (c : K) (j : ℕ) :
    PN M ((newtonSub f γ μ c).coeff j) := by
  rw [newtonSub_coeff]
  refine PN.sum _ _ fun i _ => PN.mul ?_ (PN.C _ _)
  obtain ⟨k, rfl⟩ := hμ
  exact ((PN.single' ⟨-k, by push_cast; ring⟩ 1).mul (hf i)).mul ((PN.single' hγ 1).pow i)

end W32P43.Own
