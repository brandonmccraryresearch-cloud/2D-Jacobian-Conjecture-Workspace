/-
W32-P43b — OWN-track Newton–Puiseux, part 2: Hensel's lemma for a simple root at 0 of a
(not necessarily monic) polynomial over `K⟦t⟧`, reduced to Mathlib's `HenselianRing` instance for
`K⟦t⟧` (adic completeness at `(t)`) by the reversal trick
`Ĝ(Z) = Σ_k b_k Z^{D-k}`, `b_0 = 1`, `b_k = c₀^{k-1} F_k`, so that `c₀·Ĝ(Z) = Z^D·F(c₀/Z)`;
and its transport to `HahnSeries ℚ K` along `ι_N`.  FRESH CODE (no Cureton code).
-/
import W32P43b.Own.Basic

set_option autoImplicit false

namespace W32P43.Own

open Polynomial

variable {K : Type*} [Field K]

local notation "φ" => (PowerSeries.constantCoeff (R := K))

theorem mem_span_X_iff {a : PowerSeries K} :
    a ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} ↔ φ a = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- **Hensel over `K⟦t⟧` (simple root at 0, any polynomial).** -/
theorem hensel_ps (F : Polynomial (PowerSeries K)) (h0 : φ (F.coeff 0) = 0)
    (h1 : φ (F.coeff 1) ≠ 0) : ∃ w : PowerSeries K, F.eval w = 0 ∧ φ w = 0 := by
  classical
  set c₀ := F.coeff 0 with hc₀
  set d := F.natDegree with hd
  have hd1 : 1 ≤ d := by
    rw [hd]; apply le_natDegree_of_ne_zero
    intro h; rw [h, map_zero] at h1; exact h1 rfl
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set D := d + 1 with hD
  let b : ℕ → PowerSeries K := fun k => if k = 0 then 1 else c₀ ^ (k - 1) * F.coeff k
  let G : Polynomial (PowerSeries K) := ∑ k ∈ Finset.range (d + 1), monomial (D - k) (b k)
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = F.coeff 1 := by simp [b]
  have hbk : ∀ k, 2 ≤ k → φ (b k) = 0 := by
    intro k hk
    simp only [b, if_neg (show k ≠ 0 by omega), map_mul, map_pow, ← hc₀, h0]
    rw [zero_pow (by omega), zero_mul]
  have hcb : ∀ k, c₀ * b k = c₀ ^ k * F.coeff k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [b, hc₀]
    · simp only [b, if_neg hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]; ring
  -- G is monic of degree D
  have hGsplit : G = X ^ D + ∑ k ∈ Finset.range d, monomial (D - (k + 1)) (b (k + 1)) := by
    simp only [G]
    rw [Finset.sum_range_succ', hb0, Nat.sub_zero, ← monomial_one_right_eq_X_pow, add_comm]
  have hGmonic : G.Monic := by
    rw [hGsplit]
    apply monic_X_pow_add
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [coeff_monomial, if_neg]
    have : D - (k + 1) < D := by omega
    intro h; rw [h] at this; exact absurd hm (not_le.2 (by exact_mod_cast this))
  -- key identity
  have hkey : ∀ Z Y : PowerSeries K, Z * Y = 1 → c₀ * G.eval Z = Z ^ D * F.eval (c₀ * Y) := by
    intro Z Y hZY
    simp only [G]
    rw [eval_finset_sum, eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [eval_monomial]
    have hZ : Z ^ D = Z ^ (D - k) * Z ^ k := by rw [← pow_add]; congr 1; omega
    have hZYk : Z ^ k * Y ^ k = 1 := by rw [← mul_pow, hZY, one_pow]
    rw [hZ, mul_pow]
    linear_combination Z ^ (D - k) * hcb k - Z ^ (D - k) * c₀ ^ k * F.coeff k * hZYk
  -- residue computations
  set u := φ (F.coeff 1) with hu
  have hGres : ∀ a : K, G.eval₂ φ a = a ^ D + u * a ^ (D - 1) := by
    intro a
    simp only [G]
    rw [eval₂_finset_sum, hd', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp only [eval₂_monomial, hb0, hb1, map_one, Nat.sub_zero, zero_add]
      ring
    · intro k _
      rw [eval₂_monomial, hbk (k + 1 + 1) (by omega), zero_mul]
  have hG'res : ∀ a : K, (derivative G).eval₂ φ a =
      (D : K) * a ^ (D - 1) + u * ((D - 1 : ℕ) : K) * a ^ (D - 1 - 1) := by
    intro a
    simp only [G]
    rw [derivative_sum, eval₂_finset_sum, hd', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero]
    · simp only [derivative_monomial, eval₂_monomial, hb0, hb1, map_mul, map_one, map_natCast,
        Nat.sub_zero, zero_add]
      ring
    · intro k _
      rw [derivative_monomial, eval₂_monomial, map_mul, hbk (k + 1 + 1) (by omega), zero_mul,
        zero_mul]
  -- apply Hensel at a₀ = -F₁
  set a₀ : PowerSeries K := -F.coeff 1 with ha₀
  have hφa₀ : φ a₀ = -u := by rw [ha₀, map_neg]
  have hDd : D = d' + 2 := by omega
  have hev : G.eval a₀ ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} := by
    rw [mem_span_X_iff, ← eval₂_hom, hφa₀, hGres, hDd]
    rw [show d' + 2 - 1 = d' + 1 by omega]
    ring
  have hunit : IsUnit ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K)}))
      ((derivative G).eval a₀)) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff, ← eval₂_hom, hφa₀, hG'res, hDd, isUnit_iff_ne_zero]
    rw [show d' + 2 - 1 = d' + 1 by omega, Nat.add_sub_cancel]
    have : ((d' + 2 : ℕ) : K) * (-u) ^ (d' + 1) + u * ((d' + 1 : ℕ) : K) * (-u) ^ d' =
        (-u) ^ (d' + 1) := by push_cast; ring
    rw [this]
    exact pow_ne_zero _ (neg_ne_zero.2 h1)
  obtain ⟨Z, hZroot, hZa₀⟩ := HenselianRing.is_henselian G hGmonic a₀ hev hunit
  have hφZ : φ Z = -u := by
    rw [mem_span_X_iff, map_sub, hφa₀, sub_eq_zero] at hZa₀; exact hZa₀
  have hZne : φ Z ≠ 0 := by rw [hφZ]; exact neg_ne_zero.2 h1
  refine ⟨c₀ * Z⁻¹, ?_, ?_⟩
  · have h := hkey Z Z⁻¹ (PowerSeries.mul_inv_cancel Z hZne)
    rw [hZroot.eq_zero, mul_zero] at h
    have hZ0 : Z ^ D ≠ 0 := pow_ne_zero _ (fun h => hZne (by rw [h, map_zero]))
    exact (mul_eq_zero.1 h.symm).resolve_left hZ0
  · rw [map_mul, h0, zero_mul]

/-- **Hensel in `HahnSeries ℚ K`.** If the coefficients of `f` are integral and `(1/N)ℤ`-supported,
`f₀` has positive order and `f₁` has order 0, then `f` has a root of positive order,
`(1/N)ℤ`-supported. -/
theorem hensel1 (N : ℕ) (hN : 0 < N) (f : Polynomial (HahnSeries ℚ K))
    (hP : ∀ i, PN N (f.coeff i)) (hI : ∀ i, Int0 (f.coeff i))
    (h0 : (f.coeff 0).coeff 0 = 0) (h1 : (f.coeff 1).coeff 0 ≠ 0) :
    ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ PN N w ∧ Pos w := by
  classical
  let F : Polynomial (PowerSeries K) :=
    ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (pre N (f.coeff i))
  have hFc : ∀ i, F.coeff i = pre N (f.coeff i) := by
    intro i
    simp only [F]
    rw [finsetSum_coeff]
    by_cases hi : i < f.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [coeff_monomial, if_pos rfl]
      · intro b _ hb; rw [coeff_monomial, if_neg hb]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega), pre_zero]
      intro b hb; rw [coeff_monomial, if_neg]; intro h; subst h; exact hi (Finset.mem_range.1 hb)
  have hmap : F.map (iota N hN) = f := by
    ext i
    rw [coeff_map, hFc, iota_pre hN (hP i) (hI i)]
  obtain ⟨w, hw, hw0⟩ := hensel_ps F (by rw [hFc, constantCoeff_pre, h0])
    (by rw [hFc, constantCoeff_pre]; exact h1)
  refine ⟨iota N hN w, ?_, pn_iota hN w, pos_iota hN hw0⟩
  rw [← hmap, eval_map, eval₂_hom, hw, map_zero]

end W32P43.Own
