

/- ==================== KILL TEST S1 (Dragon, 2026-12-19) ====================
   Claim C2 (Academia batch 2): the hypothesis `h` of the filed
   `f_discharge_lp_s6` quantifies over EVERY unit C (with a chosen unit `u`,
   `↑u = C`). At C = 1 the coefficient of `FpolyLp` at -3 is 0; at
   C = x = single (-1) 1 it is 1. `cancel` at m = -3 then forces
   Q.coeff (-3) = 0 and Q.coeff (-3) = 1. -/

/-- x = single (-1) 1 as a unit of `LaurentSeries (LaurentPolynomial K)`. -/
noncomputable def ktUx : (LaurentSeries (LaurentPolynomial K))ˣ where
  val := HahnSeries.single (-1 : ℤ) (1 : LaurentPolynomial K)
  inv := HahnSeries.single (1 : ℤ) (1 : LaurentPolynomial K)
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

theorem kt_Fpoly_one_coeff (α₂ α₁ α₀ αm1 : LaurentPolynomial K) :
    (FpolyLp (1 : LaurentSeries (LaurentPolynomial K)) 1 α₂ α₁ α₀ αm1).coeff (-3) = 0 := by
  simp only [FpolyLp, inv_one, Units.val_one, one_pow, mul_one,
    HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_one]
  norm_num

theorem kt_Fpoly_x_coeff (α₂ α₁ α₀ αm1 : LaurentPolynomial K) :
    (FpolyLp ((ktUx : (LaurentSeries (LaurentPolynomial K))ˣ) :
      LaurentSeries (LaurentPolynomial K)) ktUx α₂ α₁ α₀ αm1).coeff (-3) = 1 := by
  have hinv : ((ktUx⁻¹ : (LaurentSeries (LaurentPolynomial K))ˣ) :
      LaurentSeries (LaurentPolynomial K)) =
      HahnSeries.single (1 : ℤ) (1 : LaurentPolynomial K) := rfl
  have hval : ((ktUx : (LaurentSeries (LaurentPolynomial K))ˣ) :
      LaurentSeries (LaurentPolynomial K)) =
      HahnSeries.single (-1 : ℤ) (1 : LaurentPolynomial K) := rfl
  simp only [FpolyLp, hinv, hval, HahnSeries.single_pow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, HahnSeries.coeff_add, HahnSeries.coeff_single]
  norm_num

/-- KILL TEST S1: the hypothesis `h` of the filed `f_discharge_lp_s6`
    (verbatim form) is unsatisfiable: it yields `False` for every Q, α's. -/
theorem f_discharge_lp_s6_h_inconsistent (Q : LaurentSeries (LaurentPolynomial K))
    (α₂ α₁ α₀ αm1 : LaurentPolynomial K)
    (h : ∀ (C : LaurentSeries (LaurentPolynomial K))
      (u : (LaurentSeries (LaurentPolynomial K))ˣ),
      (u : LaurentSeries (LaurentPolynomial K)) = C →
      GGV1InputsLp C Q u α₂ α₁ α₀ αm1) : False := by
  have h1 := (h 1 1 rfl).cancel (-3) (by norm_num)
  have h2 := (h _ ktUx rfl).cancel (-3) (by norm_num)
  rw [HahnSeries.coeff_sub, kt_Fpoly_one_coeff, sub_zero] at h1
  rw [HahnSeries.coeff_sub, kt_Fpoly_x_coeff, h1, zero_sub, neg_eq_zero] at h2
  exact one_ne_zero h2

/-- Consequence: the full filed hypothesis list of `f_discharge_lp_s6` is
    jointly unsatisfiable (the theorem is vacuous). -/
theorem f_discharge_lp_s6_hyps_inconsistent (Pcoef : ℤ → LaurentPolynomial K)
    (_hPsupp : ∀ n : ℤ, 6 < n → Pcoef n = 0) (_hPneg : ∀ n : ℤ, n < 0 → Pcoef n = 0)
    (_hq0 : Pcoef 6 = (T 1 : LaurentPolynomial K) ^ 2)
    (_hP21 : ∀ k : ℤ, 1 ≤ k → lpMaxDeg (Pcoef (6 - k)) ≤ 2 + 2 * k)
    (_hP1m1 : ∀ k : ℤ, 1 ≤ k → lpMinDeg (Pcoef (6 - k)) ≤ k - 2)
    (Q : LaurentSeries (LaurentPolynomial K)) (α₂ α₁ α₀ αm1 : LaurentPolynomial K)
    (h : ∀ (C : LaurentSeries (LaurentPolynomial K))
      (u : (LaurentSeries (LaurentPolynomial K))ˣ),
      (u : LaurentSeries (LaurentPolynomial K)) = C →
      GGV1InputsLp C Q u α₂ α₁ α₀ αm1) : False :=
  f_discharge_lp_s6_h_inconsistent Q α₂ α₁ α₀ αm1 h
