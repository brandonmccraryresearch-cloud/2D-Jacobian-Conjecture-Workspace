

/- ==================== CORRECTED DRAFT (Dragon, 2026-12-19; NOT committed) ====================
   [GGV1] Prop 2.1(2) (arXiv 1401.1784 TeX l.514-540; published J. Algebra 471
   (2017)): hypothesis is [P,Q] = 0 (TeX `[P,Q]\! =\! 0`; `\!` is a negative
   thin space, not a negation), (mu,tau) != (0,0), P,Q != 0, m,n in Z coprime,
   n*tau = m*mu.  Pinned here at the KTerm (l = 1) level with m,n : ℕ (the
   mu*tau >= 0 clause), as the original pin did. -/

/-- [GGV1] Prop 2.1(2b), CORRECTED pin: bracket ZERO, P,Q nonzero. -/
def prop21_two_corr {K : Type*} [Field K] {ρ σ : Int}
    (termsP termsQ : List (KTerm K)) (τ μ : Int) (m n : ℕ) : Prop :=
  (∃ e, coeffAt e termsP ≠ 0) →
  (∃ e, coeffAt e termsQ ≠ 0) →
  (∀ e, coeffAt e termsP ≠ 0 → dirVal ρ σ e.1 e.2 = τ) →
  (∀ e, coeffAt e termsQ ≠ 0 → dirVal ρ σ e.1 e.2 = μ) →
  (∀ t, coeffAt t (pbracket termsP termsQ) = 0) →
  (τ ≠ 0 ∨ μ ≠ 0) →
  (Int.gcd (m : Int) (n : Int) = 1) →
  ((n : Int) * τ = (m : Int) * μ) →
  ∃ R : List (KTerm K), ∃ lamP lamQ : K, lamP ≠ 0 ∧ lamQ ≠ 0 ∧
    pEq termsP (pscale lamP (ppow R m)) ∧
    pEq termsQ (pscale lamQ (ppow R n))

/-- (2b) => (2a) under the corrected pin (proof body identical to the filed
    `prop21_two_a_of_b`; only the hypothesis list changes). -/
theorem prop21_two_a_of_b_corr {K : Type*} [Field K] {ρ σ : Int}
    {termsP termsQ : List (KTerm K)} {τ μ : Int} {m n : ℕ}
    (hP0 : ∃ e, coeffAt e termsP ≠ 0)
    (hQ0 : ∃ e, coeffAt e termsQ ≠ 0)
    (hP : ∀ e, coeffAt e termsP ≠ 0 → dirVal ρ σ e.1 e.2 = τ)
    (hQ : ∀ e, coeffAt e termsQ ≠ 0 → dirVal ρ σ e.1 e.2 = μ)
    (hbr0 : ∀ t, coeffAt t (pbracket termsP termsQ) = 0)
    (hne : τ ≠ 0 ∨ μ ≠ 0)
    (hcop : Int.gcd (m : Int) (n : Int) = 1)
    (hrat : (n : Int) * τ = (m : Int) * μ)
    (hb : prop21_two_corr (ρ := ρ) (σ := σ) termsP termsQ τ μ m n) :
    ∃ α : K, α ≠ 0 ∧ pEq (ppow termsP n) (pscale α (ppow termsQ m)) := by
  obtain ⟨R, lamP, lamQ, hlamP, hlamQ, hPeq, hQeq⟩ :=
    hb hP0 hQ0 hP hQ hbr0 hne hcop hrat
  refine ⟨lamP ^ n / lamQ ^ m,
    div_ne_zero (pow_ne_zero n hlamP) (pow_ne_zero m hlamQ), ?_⟩
  have hPn : pEq (ppow termsP n) (pscale (lamP ^ n) (ppow R (m * n))) :=
    pEq_trans (pEq_trans (ppow_congr hPeq n) (pscale_ppow (ppow R m) lamP n))
      (pscale_congr (ppow_mul_kt R m n))
  have hQm : pEq (ppow termsQ m) (pscale (lamQ ^ m) (ppow R (n * m))) :=
    pEq_trans (pEq_trans (ppow_congr hQeq m) (pscale_ppow (ppow R n) lamQ m))
      (pscale_congr (ppow_mul_kt R n m))
  have hα : lamP ^ n / lamQ ^ m * lamQ ^ m = lamP ^ n :=
    div_mul_cancel₀ _ (pow_ne_zero m hlamQ)
  have h2 : pEq (pscale (lamP ^ n / lamQ ^ m) (ppow termsQ m))
      (pscale (lamP ^ n) (ppow R (m * n))) := by
    apply pEq_trans (pscale_congr hQm)
    apply pEq_trans (pscale_pscale _ _ _)
    rw [hα, mul_comm n m]
    exact pEq_refl _
  exact pEq_trans hPn (pEq_symm h2)

/-- NON-VACUOUSNESS WITNESS (AM-W54-CR3) for the corrected theorem:
    P = x^2, Q = x^3, R = x over ℚ, weights (ρ,σ) = (1,0), (τ,μ) = (2,3),
    (m,n) = (2,3). Every hypothesis of `prop21_two_a_of_b_corr`, including
    `prop21_two_corr` itself, holds. -/
theorem prop21_two_a_of_b_corr_nonvacuous :
    let P : List (KTerm ℚ) := [(((2 : Int), (0 : Int)), (1 : ℚ))]
    let Q : List (KTerm ℚ) := [(((3 : Int), (0 : Int)), (1 : ℚ))]
    (∃ e, coeffAt e P ≠ 0) ∧ (∃ e, coeffAt e Q ≠ 0) ∧
    (∀ e, coeffAt e P ≠ 0 → dirVal 1 0 e.1 e.2 = 2) ∧
    (∀ e, coeffAt e Q ≠ 0 → dirVal 1 0 e.1 e.2 = 3) ∧
    (∀ t, coeffAt t (pbracket P Q) = 0) ∧
    ((2 : Int) ≠ 0 ∨ (3 : Int) ≠ 0) ∧
    Int.gcd ((2 : ℕ) : Int) ((3 : ℕ) : Int) = 1 ∧
    ((3 : ℕ) : Int) * 2 = ((2 : ℕ) : Int) * 3 ∧
    prop21_two_corr (ρ := 1) (σ := 0) P Q 2 3 2 3 := by
  intro P Q
  refine ⟨⟨((2 : Int), (0 : Int)), ?_⟩, ⟨((3 : Int), (0 : Int)), ?_⟩, ?_, ?_, ?_,
    Or.inl (by norm_num), by decide, by norm_num, ?_⟩
  · simp [P, coeffAt]
  · simp [Q, coeffAt]
  · intro e he
    by_cases h : ((2 : Int), (0 : Int)) = e
    · subst h; simp [dirVal]
    · exfalso; apply he; simp [P, coeffAt, h]
  · intro e he
    by_cases h : ((3 : Int), (0 : Int)) = e
    · subst h; simp [dirVal]
    · exfalso; apply he; simp [Q, coeffAt, h]
  · intro t
    simp [P, Q, coeffAt, pbracket, crossProd]
  · intro _ _ _ _ _ _ _ _
    refine ⟨[(((1 : Int), (0 : Int)), (1 : ℚ))], 1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
    · intro e
      by_cases h : ((2 : Int), (0 : Int)) = e
      · subst h; norm_num [P, coeffAt, pscale, ppow, pmul, expAdd]
      · have h' : ¬ ((1 : Int) + (1 + 0), (0 : Int) + (0 + 0)) = e := by
          intro h2; apply h; rw [← h2]; norm_num
        simp [P, coeffAt, pscale, ppow, pmul, expAdd, h, h']
    · intro e
      by_cases h : ((3 : Int), (0 : Int)) = e
      · subst h; norm_num [Q, coeffAt, pscale, ppow, pmul, expAdd]
      · have h' : ¬ ((1 : Int) + (1 + (1 + 0)), (0 : Int) + (0 + (0 + 0))) = e := by
          intro h2; apply h; rw [← h2]; norm_num
        simp [Q, coeffAt, pscale, ppow, pmul, expAdd, h, h']

/-- The corrected theorem applied to the witness gives a genuine (2a)
    instance: (x^2)^3 = α (x^3)^2. -/
theorem prop21_two_a_of_b_corr_witness_applied :
    ∃ α : ℚ, α ≠ 0 ∧ pEq (ppow [(((2 : Int), (0 : Int)), (1 : ℚ))] 3)
      (pscale α (ppow [(((3 : Int), (0 : Int)), (1 : ℚ))] 2)) := by
  obtain ⟨hP0, hQ0, hP, hQ, hbr0, hne, hcop, hrat, hb⟩ := prop21_two_a_of_b_corr_nonvacuous
  exact prop21_two_a_of_b_corr hP0 hQ0 hP hQ hbr0 hne hcop hrat hb
