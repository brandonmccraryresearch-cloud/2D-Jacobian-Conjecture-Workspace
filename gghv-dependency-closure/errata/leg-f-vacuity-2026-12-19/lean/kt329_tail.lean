

/- ==================== KILL TEST S2 (Dragon, 2026-12-19) ====================
   Claim C3 (Academia batch 2): the universal premise `hfin` of the filed
   `prop329_of_data` is false over any field of characteristic zero.
   Witness AdmStep: (ρ,σ) = (1,-2), R = x + x³y, G = -(x⁻¹ + x y)/2, i = 1,
   st(R) = (3,1), en(R) = (1,0). Homogeneity value v_{1,-2}(R) = 1 = -(ρ+σ),
   so FinitasData's `hℓ : -(ρ+σ) < u` with `hvCprev : u = v_{1,-2}(st R) = 1`
   would need 1 < 1. -/

/-- The concrete term list R = x + x³y (exponents (1,0), (3,1)). -/
def ktR : List Term := [((1, 0), 1), ((3, 1), 1)]

/-- G = -(x⁻¹ + x y)/2 as a K-term list. -/
def ktG (K : Type*) [Field K] : List (KTerm K) :=
  [((-1, 0), -(1 / 2 : K)), ((1, 1), -(1 / 2 : K))]

theorem kt_stFace_R : stFace 1 (-2) ktR = some ((3, 1), 1) := by decide
theorem kt_enFace_R : enFace 1 (-2) ktR = some ((1, 0), 1) := by decide

/-- [G,R] = R¹ coefficientwise, over any field of characteristic zero. -/
theorem kt_bracket_GR (K : Type*) [Field K] [CharZero K] :
    pEq (pbracket (ktG K) (termsToKTerm ktR)) (ppow (termsToKTerm ktR) 1) := by
  intro e
  obtain ⟨a, b⟩ := e
  simp only [pbracket, ppow, pmul, ktG, ktR, termsToKTerm, termToKTerm, coeffAt,
    brkExp, crossProd, expAdd, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.sum_cons,
    List.sum_nil, Prod.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring) | skip
  all_goals (try (subst_vars; norm_num at *))

/-- The witness admissible step. -/
def ktStep (K : Type*) [Field K] [CharZero K] : AdmStep K where
  ρ := 1
  σ := -2
  hdir := by decide
  hord := by decide
  R := ktR
  hhomog := ⟨1, by decide⟩
  hnonmono := ⟨((1, 0), 1), ((3, 1), 1), by decide, by decide, by decide⟩
  Cprev := (3, 1)
  Cnew := (1, 0)
  hst := ⟨((3, 1), 1), kt_stFace_R, rfl⟩
  hen := ⟨((1, 0), 1), kt_enFace_R, rfl⟩
  hval11 := by decide
  hvalρ := by decide
  hCnn := by decide
  hbr := ⟨ktG K, 1, kt_bracket_GR K⟩

/-- KILL TEST S2: the universal premise `hfin` of `prop329_of_data` (verbatim
    form) is false over any field of characteristic zero. -/
theorem prop329_of_data_hfin_false (K : Type*) [Field K] [CharZero K] :
    ¬ (∀ s : AdmStep K, ∃ D : FinitasData K, D.ρ = s.ρ ∧ D.σ = s.σ ∧
      D.Cprev = s.Cprev ∧ D.Cnew = s.Cnew ∧ D.N1 = N1_of s.Cprev s.Cnew ∧
      D.N2 = N2_of s.Cprev) := by
  intro hfin
  obtain ⟨D, hρ, hσ, hCp, -, -, -⟩ := hfin (ktStep K)
  have h1 := D.hvCprev
  have h2 := D.hℓ
  have hρ' : D.ρ = 1 := hρ
  have hσ' : D.σ = -2 := hσ
  have hCp' : D.Cprev = (3, 1) := hCp
  rw [hρ', hσ', hCp'] at h1
  rw [hρ', hσ'] at h2
  simp only [dirVal] at h1
  omega

/-- Consequence: the filed `prop329_of_data` hypothesis list is jointly
    unsatisfiable over ℚ (so the theorem and its three users are vacuous). -/
theorem prop329_of_data_hyps_inconsistent {wp n' : ℕ} (_hwp : 0 < wp) (_hn' : 2 ≤ n')
    (hfin : ∀ s : AdmStep ℚ, ∃ D : FinitasData ℚ, D.ρ = s.ρ ∧ D.σ = s.σ ∧
      D.Cprev = s.Cprev ∧ D.Cnew = s.Cnew ∧ D.N1 = N1_of s.Cprev s.Cnew ∧
      D.N2 = N2_of s.Cprev)
    (_hSE : ∀ s : AdmStep ℚ,
      s.Cnew = ((wp * n' : Int), (wp * (n' - 1) : Int)) →
      0 < dirVal (n' - 1 : Int) (-(n' : Int)) s.Cprev.1 s.Cprev.2) : False :=
  prop329_of_data_hfin_false ℚ hfin
