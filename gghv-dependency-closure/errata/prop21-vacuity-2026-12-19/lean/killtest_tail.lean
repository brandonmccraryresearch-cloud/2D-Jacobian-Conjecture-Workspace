

/- ==================== KILL TEST (Dragon, 2026-12-19) ====================
   Claim CP-4: the hypotheses of `prop21_two_a_of_b` are jointly unsatisfiable
   over any field of characteristic zero: a common base R forces
   [lamP R^m, lamQ R^n] = 0 coefficientwise, contradicting `hbr`. -/

/-- Bracket antisymmetry, coefficientwise (any field). -/
theorem kt_pbracket_antisymm {K : Type*} [Field K] (X Y : List (KTerm K)) (e : Int × Int) :
    coeffAt e (pbracket X Y) = - coeffAt e (pbracket Y X) := by
  rw [coeffAt_pbracket_exp, coeffAt_pbracket_exp]
  conv_lhs => rw [← sum_flatMap, sum_flatMap_swap, sum_flatMap]
  apply sum_map_neg_of_pointwise
  intro n _
  apply sum_map_neg_of_pointwise
  intro m _
  rw [brkExp_symm m.1 n.1, cross_antisymm n.1 m.1]
  by_cases h : brkExp n.1 m.1 = e
  · rw [if_pos h, if_pos h]
    push_cast
    ring
  · rw [if_neg h, if_neg h, neg_zero]

/-- Congruence of the bracket in its right argument. -/
theorem kt_congr_right {K : Type*} [Field K] {X Y Y' : List (KTerm K)}
    (h : ∀ e, coeffAt e Y = coeffAt e Y') (e : Int × Int) :
    coeffAt e (pbracket X Y) = coeffAt e (pbracket X Y') := by
  rw [kt_pbracket_antisymm X Y e, coeffAt_pbracket_congr_left h e,
    kt_pbracket_antisymm X Y' e]

/-- Scalars pull out of the left argument of the bracket. -/
theorem kt_scale_left {K : Type*} [Field K] (c : K) (X Y : List (KTerm K)) (e : Int × Int) :
    coeffAt e (pbracket (pscale c X) Y) = c * coeffAt e (pbracket X Y) := by
  rw [coeffAt_pbracket_exp, coeffAt_pbracket_exp]
  unfold pscale
  rw [List.map_map, ← sum_map_const_mul]
  apply sum_map_congr
  intro m _
  simp only [Function.comp_apply]
  rw [← sum_map_const_mul]
  apply sum_map_congr
  intro n _
  split_ifs <;> ring

/-- Scalars pull out of the right argument of the bracket. -/
theorem kt_scale_right {K : Type*} [Field K] (c : K) (X Y : List (KTerm K)) (e : Int × Int) :
    coeffAt e (pbracket X (pscale c Y)) = c * coeffAt e (pbracket X Y) := by
  rw [kt_pbracket_antisymm X (pscale c Y) e, kt_scale_left, kt_pbracket_antisymm X Y e]
  ring

/-- The bracket with the unit list [1] vanishes. -/
theorem kt_pbracket_unit_right {K : Type*} [Field K] (X : List (KTerm K)) (e : Int × Int) :
    coeffAt e (pbracket X [(((0 : Int), (0 : Int)), (1 : K))]) = 0 := by
  rw [coeffAt_pbracket_single_right]
  simp [crossProd]

/-- [R, R^b] = 0 (characteristic zero). -/
theorem kt_bracket_R_ppow {K : Type*} [Field K] [CharZero K] (R : List (KTerm K)) :
    ∀ (b : ℕ) (e : Int × Int), coeffAt e (pbracket R (ppow R b)) = 0
  | 0, e => kt_pbracket_unit_right R e
  | b + 1, e => by
    show coeffAt e (pbracket R (pmul R (ppow R b))) = 0
    rw [kt_pbracket_antisymm, leibniz_coeff]
    have h1 : coeffAt e (pmul (pbracket R R) (ppow R b)) = 0 :=
      coeffAt_pmul_eq_zero_of_left (fun e' => coeffAt_pbracket_self e') e
    have h2 : coeffAt e (pmul R (pbracket (ppow R b) R)) = 0 :=
      coeffAt_pmul_eq_zero_of_right
        (fun e' => by rw [kt_pbracket_antisymm, kt_bracket_R_ppow R b e', neg_zero]) e
    rw [h1, h2, add_zero, neg_zero]

/-- [R^a, R^b] = 0 (characteristic zero). -/
theorem kt_bracket_ppow_ppow {K : Type*} [Field K] [CharZero K] (R : List (KTerm K)) :
    ∀ (a b : ℕ) (e : Int × Int), coeffAt e (pbracket (ppow R a) (ppow R b)) = 0
  | 0, b, e => by
    show coeffAt e (pbracket [(((0 : Int), (0 : Int)), (1 : K))] (ppow R b)) = 0
    rw [kt_pbracket_antisymm, kt_pbracket_unit_right, neg_zero]
  | a + 1, b, e => by
    show coeffAt e (pbracket (pmul R (ppow R a)) (ppow R b)) = 0
    rw [leibniz_coeff,
      coeffAt_pmul_eq_zero_of_left (fun e' => kt_bracket_R_ppow R b e') e,
      coeffAt_pmul_eq_zero_of_right (fun e' => kt_bracket_ppow_ppow R a b e') e,
      add_zero]

/-- KILL TEST (CP-4): the hypothesis set of `prop21_two_a_of_b` is
    inconsistent over every characteristic-zero field. -/
theorem prop21_two_a_of_b_hyps_inconsistent {K : Type*} [Field K] [CharZero K]
    {ρ σ : Int} {termsP termsQ : List (KTerm K)} {τ μ : Int} {m n : ℕ}
    (hP : ∀ e, coeffAt e termsP ≠ 0 → dirVal ρ σ e.1 e.2 = τ)
    (hQ : ∀ e, coeffAt e termsQ ≠ 0 → dirVal ρ σ e.1 e.2 = μ)
    (hbr : ∃ t, coeffAt t (pbracket termsP termsQ) ≠ 0)
    (hne : τ ≠ 0 ∨ μ ≠ 0)
    (hcop : Int.gcd (m : Int) (n : Int) = 1)
    (hrat : (n : Int) * τ = (m : Int) * μ)
    (hb : prop21_two (ρ := ρ) (σ := σ) termsP termsQ τ μ m n) : False := by
  obtain ⟨R, lamP, lamQ, _, _, hPeq, hQeq⟩ := hb hP hQ hbr hne hcop hrat
  obtain ⟨t, ht⟩ := hbr
  apply ht
  rw [coeffAt_pbracket_congr_left hPeq t, kt_congr_right hQeq t, kt_scale_left,
    kt_scale_right, kt_bracket_ppow_ppow, mul_zero, mul_zero]

/-- The pinned `prop21_two` is FALSE at a concrete instance whose premises all
    hold: P = x^2, Q = y^3 over ℚ, weights (1,1), (τ,μ) = (2,3), (m,n) = (2,3).
    (Kernel form of CP-3; follows from the kill test.) -/
theorem prop21_two_pinned_false_witness :
    ¬ prop21_two (K := ℚ) (ρ := 1) (σ := 1)
      [(((2 : Int), (0 : Int)), (1 : ℚ))] [(((0 : Int), (3 : Int)), (1 : ℚ))] 2 3 2 3 := by
  intro hb
  refine prop21_two_a_of_b_hyps_inconsistent (ρ := 1) (σ := 1) ?_ ?_ ?_
    (Or.inl (by norm_num)) (by decide) (by norm_num) hb
  · intro e he
    by_cases h : ((2 : Int), (0 : Int)) = e
    · subst h; simp [dirVal]
    · exfalso; apply he; simp [coeffAt, h]
  · intro e he
    by_cases h : ((0 : Int), (3 : Int)) = e
    · subst h; simp [dirVal]
    · exfalso; apply he; simp [coeffAt, h]
  · refine ⟨((1 : Int), (2 : Int)), ?_⟩
    norm_num [coeffAt, pbracket, brkExp, crossProd]
