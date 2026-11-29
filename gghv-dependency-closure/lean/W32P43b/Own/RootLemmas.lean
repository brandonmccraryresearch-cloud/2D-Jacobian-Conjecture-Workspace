/-
W32-P43b — OWN-track Newton–Puiseux, part 4 (brief item 2): **termination with an explicit
ramification counter**.

`root_height r`: let `f ∈ (HahnSeries ℚ K)[Y]` have integral, `(1/N)ℤ`-supported coefficients, with
`aⱼ` of positive order for `j < r` and `a_r` of order 0 (the reduction has `Y`-order `r ≥ 1`).
Then `f` has a root `w` of positive order with support in `(1/(N n))ℤ` for some `1 ≤ n ≤ r`.

Proof (strong induction on `r`; char 0, `K` algebraically closed):
* `r = 1`: Hensel (`hensel1`).
* `r ≥ 2`: (Taylor shift) a positive-order root `u` of the Hasse derivative `D^{(r-1)} f` (height 1,
  Hensel) gives `f₂ = f(Y + u)` with the same height `r` and `Y^{r-1}`-coefficient exactly `0`;
  (Newton step) `γ = min_{i<r} ord(f₂ᵢ)/(r-i) > 0`, `μ = rγ`; the edge polynomial `E` has degree `r`,
  zero `Y^{r-1}`-coefficient and a second monomial, so it has a root `c ≠ 0` of multiplicity
  `s < r` (else `E = e(Y-c)^r` has `Y^{r-1}`-coefficient `-rce ≠ 0`); with `q' = den(Nγ)` every edge
  index is `≡ r mod q'`, so `E(ζY) = ζ^r E(Y)` for `ζ^{q'} = 1`, the `q'` roots `cζᵏ` all have
  multiplicity `≥ s`, and `q'·s ≤ r`.  `newton_step` gives height `s` for
  `f₃ = x^{-μ} f₂(x^γ(c+Y))` over `(1/(Nq'))ℤ`; induction gives `n'≤ s`; `n = q'n' ≤ q's ≤ r`.
FRESH CODE (no Cureton code).
-/
import W32P43b.Own.NewtonStep

set_option autoImplicit false

namespace W32P43.Own

open Polynomial

variable {K : Type*} [Field K]

theorem edge_coeff (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (i : ℕ) :
    (edge f γ μ).coeff i = (f.coeff i).coeff (μ - i * γ) := by
  unfold edge
  rw [finsetSum_coeff]
  by_cases hi : i < f.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rfl
    · intro b hb; rw [coeff_monomial, if_neg]; intro h; subst h; exact hi (Finset.mem_range.1 hb)

theorem natCast_mul_coeff (m : ℕ) (a : HahnSeries ℚ K) (q : ℚ) :
    ((m : HahnSeries ℚ K) * a).coeff q = (m : K) * a.coeff q := by
  rw [← map_natCast (HahnSeries.C (Γ := ℚ) (R := K)) m, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

theorem int0_natCast (m : ℕ) : Int0 (m : HahnSeries ℚ K) := by
  rw [← map_natCast (HahnSeries.C (Γ := ℚ) (R := K)) m]; exact Int0.C _

theorem pn_natCast (N m : ℕ) : PN N (m : HahnSeries ℚ K) := by
  rw [← map_natCast (HahnSeries.C (Γ := ℚ) (R := K)) m]; exact PN.C _ _

/-- an integral nonzero series with zero constant term has positive order -/
theorem order_pos_of {a : HahnSeries ℚ K} (ha : Int0 a) (h0 : a.coeff 0 = 0) (hne : a ≠ 0) :
    0 < a.order := by
  have := (pos_iff.2 ⟨ha, h0⟩) a.order (by rwa [Ne, HahnSeries.coeff_order_eq_zero])
  exact this

/-- a polynomial over an algebraically closed field with two nonzero coefficients has a nonzero
root -/
theorem exists_ne_zero_root [IsAlgClosed K] {E : K[X]} {i j : ℕ} (hij : i ≠ j)
    (hi : E.coeff i ≠ 0) (hj : E.coeff j ≠ 0) : ∃ c : K, c ≠ 0 ∧ E.IsRoot c := by
  have hE : E ≠ 0 := fun h => hi (by rw [h, coeff_zero])
  obtain ⟨Q, hQ, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd E hE 0
  set m := rootMultiplicity 0 E
  rw [map_zero, sub_zero] at hQ hndvd
  have hQ0 : Q.coeff 0 ≠ 0 := fun h => hndvd (X_dvd_iff.2 h)
  have hdeg : Q.degree ≠ 0 := by
    intro hd
    have hQC := eq_C_of_degree_eq_zero hd
    have hc : ∀ k, E.coeff k ≠ 0 → k = m := by
      intro k hk
      rw [hQ, hQC, coeff_X_pow_mul'] at hk
      split_ifs at hk with hkm
      · rw [coeff_C] at hk
        split_ifs at hk with h0
        · omega
        · exact absurd rfl hk
      · exact absurd rfl hk
    exact hij ((hc i hi).trans (hc j hj).symm)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q hdeg
  refine ⟨c, ?_, ?_⟩
  · intro h0; subst h0; rw [IsRoot, ← coeff_zero_eq_eval_zero] at hc; exact hQ0 hc
  · rw [IsRoot, hQ, eval_mul, hc.eq_zero, mul_zero]

/-- if `m · x` is an integer then `den x ∣ m` -/
theorem den_dvd_of_mul_int {x : ℚ} {m : ℤ} {k : ℤ} (h : (m : ℚ) * x = k) : (x.den : ℤ) ∣ m := by
  have hx : x = x.num / x.den := (Rat.num_div_den x).symm
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have h2 : (m : ℚ) * x.num = k * x.den := by
    rw [hx] at h; field_simp at h; linarith
  have h3 : m * x.num = k * x.den := by exact_mod_cast h2
  have hcop : IsCoprime (x.den : ℤ) x.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact_mod_cast x.reduced
  exact hcop.dvd_of_dvd_mul_right ⟨k, by rw [h3, mul_comm]⟩

/-- `(X - C c)^r` dividing a polynomial of degree `≤ r` with zero `Y^{r-1}` coefficient forces
`c = 0` (char 0), for `r ≥ 1`. -/
theorem mult_lt_of_coeff_pred_zero [CharZero K] {E : K[X]} (hE : E ≠ 0) {r : ℕ} (hr : 1 ≤ r)
    (hdeg : E.natDegree ≤ r) (hpred : E.coeff (r - 1) = 0) {c : K} (hc : c ≠ 0) :
    rootMultiplicity c E < r := by
  by_contra hge
  push_neg at hge
  obtain ⟨Q, hQ⟩ := (le_rootMultiplicity_iff hE).1 hge
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hE hQ
  have hnd : E.natDegree = r + Q.natDegree := by
    rw [hQ, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hQ0, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hQd : Q.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hQd] at hQ
  have hq0 : Q.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero, mul_zero] at hQ; exact hE hQ
  rw [hQ, coeff_mul_C, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow,
    show r - (r - 1) = 1 by omega, pow_one, Nat.choose_symm_of_eq_add (show r = (r - 1) + 1 by omega),
    Nat.choose_one_right] at hpred
  have hr0 : (r : K) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hc) hr0) hq0) hpred

/-- **root symmetry.** If every nonzero coefficient index of `E` is `≡ r (mod q)` and `≤ r`, and
`ζ^q = 1`, then `(X - C c)^s ∣ E` implies `(X - C (ζ c))^s ∣ E` (`ζ ≠ 0`). -/
theorem dvd_of_sym [Infinite K] {E : K[X]} {r q : ℕ} (hq : 0 < q)
    (hE : ∀ i, E.coeff i ≠ 0 → i ≤ r ∧ (q : ℤ) ∣ (r : ℤ) - i) {ζ : K} (hζ : ζ ^ q = 1)
    {c : K} {s : ℕ} (hdvd : (X - Polynomial.C c) ^ s ∣ E) :
    (X - Polynomial.C (ζ * c)) ^ s ∣ E := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at hζ; exact zero_ne_one hζ
  have hsym : ∀ y : K, E.eval (ζ⁻¹ * y) = ζ⁻¹ ^ r * E.eval y := by
    intro y
    rw [eval_eq_sum_range, eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : E.coeff i = 0
    · rw [hi, zero_mul, zero_mul, mul_zero]
    obtain ⟨hir, k, hk⟩ := hE i hi
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hk0 : 0 ≤ k := by
      by_contra hc; push_neg at hc
      have : (r : ℤ) - i ≥ 0 := by omega
      nlinarith
    lift k to ℕ using hk0
    have hk' : r = i + q * k := by
      have : ((r : ℕ) : ℤ) = ((i + q * k : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hpow : ζ⁻¹ ^ r = ζ⁻¹ ^ i := by
      rw [hk', pow_add, pow_mul, inv_pow ζ q, hζ, inv_one, one_pow, mul_one]
    rw [hpow, mul_pow]; ring
  have hcomp : E.comp (Polynomial.C ζ⁻¹ * X) = Polynomial.C (ζ⁻¹ ^ r) * E := by
    apply Polynomial.funext
    intro y
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C, hsym]
  obtain ⟨Q, hQ⟩ := hdvd
  have h1 : Polynomial.C (ζ⁻¹ ^ r) * E =
      Polynomial.C (ζ⁻¹ ^ s) * (X - Polynomial.C (ζ * c)) ^ s * Q.comp (Polynomial.C ζ⁻¹ * X) := by
    rw [← hcomp]
    conv_lhs => rw [hQ]
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    have : Polynomial.C ζ⁻¹ * X - Polynomial.C c = Polynomial.C ζ⁻¹ * (X - Polynomial.C (ζ * c)) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel_left₀ hζ0]
    rw [this, mul_pow, ← map_pow]
  have hu : IsUnit (Polynomial.C (ζ⁻¹ ^ r)) :=
    isUnit_C.2 (isUnit_iff_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hζ0)))
  have : (X - Polynomial.C (ζ * c)) ^ s ∣ Polynomial.C (ζ⁻¹ ^ r) * E :=
    ⟨Polynomial.C (ζ⁻¹ ^ s) * Q.comp (Polynomial.C ζ⁻¹ * X), by rw [h1]; ring⟩
  exact (hu.dvd_mul_left).1 this

/-- **ramification bound for one step**: `q · s ≤ natDegree E` when the `q` roots `c ζᵏ` all have
multiplicity `≥ s`. -/
theorem card_mul_mult_le [CharZero K] [IsAlgClosed K] {E : K[X]} (hE0 : E ≠ 0) {r q : ℕ}
    (hq : 0 < q) (hE : ∀ i, E.coeff i ≠ 0 → i ≤ r ∧ (q : ℤ) ∣ (r : ℤ) - i) {c : K} (hc : c ≠ 0) :
    q * rootMultiplicity c E ≤ E.natDegree := by
  classical
  haveI : NeZero (q : K) := ⟨by exact_mod_cast hq.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K q
  set s := rootMultiplicity c E
  have hdvd : (X - Polynomial.C c) ^ s ∣ E := (le_rootMultiplicity_iff hE0).1 le_rfl
  let T : Finset K := (Finset.range q).image fun k => ζ ^ k * c
  have hT : T.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hζ.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
      (mul_right_cancel₀ hc hab)
  have hmult : ∀ x ∈ T, s ≤ rootMultiplicity x E := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx
    apply (le_rootMultiplicity_iff hE0).2
    apply dvd_of_sym hq hE _ hdvd
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hs : ∀ x ∈ T, s ≤ Multiset.count x E.roots := by
    intro x hx; rw [count_roots]; exact hmult x hx
  calc q * s = ∑ x ∈ T, s := by rw [Finset.sum_const, hT, smul_eq_mul]
    _ ≤ ∑ x ∈ T, Multiset.count x E.roots := Finset.sum_le_sum hs
    _ ≤ ∑ x ∈ E.roots.toFinset, Multiset.count x E.roots := by
        by_cases hs0 : s = 0
        · rw [Finset.sum_congr rfl (fun x hx => ?_ : ∀ x ∈ T, Multiset.count x E.roots =
            Multiset.count x E.roots)]
          · apply Finset.sum_le_sum_of_ne_zero
            intro x _ hx
            exact Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 hx)
          · rfl
        · apply Finset.sum_le_sum_of_subset
          intro x hx
          apply Multiset.mem_toFinset.2
          apply Multiset.count_pos.1
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero hs0) (hs x hx)
    _ = E.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ E.natDegree := card_roots' E

end W32P43.Own
