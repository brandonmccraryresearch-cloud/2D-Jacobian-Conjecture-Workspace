/-
W32-P43b — OWN-track Newton–Puiseux, part 5 (brief item 2): the induction `root_height` and the
ramification bound `ramBoundN` (`n ≤ deg_y f`, the sharp bound, not `(deg_y f)!`).
See `RootLemmas.lean` header for the proof plan.  FRESH CODE (no Cureton code).
-/
import W32P43b.Own.RootLemmas

set_option autoImplicit false

namespace W32P43.Own

open Polynomial

variable {K : Type*} [Field K]

/-- the reduction of `f` has `Y`-order exactly `r`, all coefficients integral -/
def Height (r : ℕ) (f : Polynomial (HahnSeries ℚ K)) : Prop :=
  (∀ i, Int0 (f.coeff i)) ∧ (∀ j < r, (f.coeff j).coeff 0 = 0) ∧ (f.coeff r).coeff 0 ≠ 0

theorem pos_single_mul {γ : ℚ} (hγ : 0 < γ) {x : HahnSeries ℚ K} (hx : Int0 x) :
    Pos (HahnSeries.single γ 1 * x) := fun q h => by
  obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
  have : q₁ = γ := by by_contra hne; exact h₁ (HahnSeries.coeff_single_of_ne hne)
  linarith [hx q₂ h₂]

/-- **Taylor shift** (char 0): a positive-order root `u` of the Hasse derivative `D^{(r-1)} f` makes
the `Y^{r-1}` coefficient of `f(Y+u)` vanish, keeping height `r`. -/
theorem taylor_height [CharZero K] {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 2 ≤ r)
    {f : Polynomial (HahnSeries ℚ K)} (hP : ∀ i, PN N (f.coeff i)) (hH : Height r f) :
    ∃ u : HahnSeries ℚ K, PN N u ∧ Pos u ∧ (∀ i, PN N ((taylor u f).coeff i)) ∧
      Height r (taylor u f) ∧ (taylor u f).coeff (r - 1) = 0 := by
  obtain ⟨hI, hlow, hr0⟩ := hH
  have hdP : ∀ k i, PN N ((hasseDeriv k f).coeff i) := fun k i => by
    rw [hasseDeriv_coeff]; exact (pn_natCast _ _).mul (hP _)
  have hdI : ∀ k i, Int0 ((hasseDeriv k f).coeff i) := fun k i => by
    rw [hasseDeriv_coeff]; exact (int0_natCast _).mul (hI _)
  have hg0 : ((hasseDeriv (r - 1) f).coeff 0).coeff 0 = 0 := by
    rw [hasseDeriv_coeff, natCast_mul_coeff, zero_add, hlow (r - 1) (by omega), mul_zero]
  have hg1 : ((hasseDeriv (r - 1) f).coeff 1).coeff 0 ≠ 0 := by
    rw [hasseDeriv_coeff, natCast_mul_coeff, show 1 + (r - 1) = r by omega]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne') hr0
  obtain ⟨u, hu, huP, hupos⟩ := hensel1 N hN (hasseDeriv (r - 1) f) (hdP _) (hdI _) hg0 hg1
  have hred : ∀ n, ((taylor u f).coeff n).coeff 0 = (f.coeff n).coeff 0 := by
    intro n
    rw [taylor_coeff, coeff0_eval (hdI n) hupos.int0, hupos.coeff_zero,
      ← coeff_zero_eq_eval_zero, red_coeff, hasseDeriv_coeff, natCast_mul_coeff, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul]
  refine ⟨u, huP, hupos, fun i => ?_, ⟨fun i => ?_, fun j hj => ?_, ?_⟩, ?_⟩
  · rw [taylor_coeff]; exact pn_eval (hdP i) huP
  · rw [taylor_coeff]; exact int0_eval (hdI i) hupos.int0
  · rw [hred]; exact hlow j hj
  · rw [hred]; exact hr0
  · rw [taylor_coeff]; exact hu

/-- **termination with ramification counter.** -/
theorem root_height [IsAlgClosed K] [CharZero K] (r : ℕ) (hr : 1 ≤ r) :
    ∀ (N : ℕ) (_ : 0 < N) (f : Polynomial (HahnSeries ℚ K)), (∀ i, PN N (f.coeff i)) →
      Height r f → ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ Pos w ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ r ∧ PN (N * n) w := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  classical
  intro N hN f hP hH
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    obtain ⟨hI, hlow, h1⟩ := hH
    obtain ⟨w, hw, hwP, hwpos⟩ := hensel1 N hN f hP hI (hlow 0 (by omega)) h1
    exact ⟨w, hw, hwpos, 1, le_rfl, le_rfl, by rwa [mul_one]⟩
  obtain ⟨u, huP, hupos, hP2, hH2, hpred⟩ := taylor_height hN hr2 hP hH
  have htrans : ∀ z, (taylor u f).eval z = 0 → f.eval (z + u) = 0 := fun z hz => by
    rw [← taylor_eval]; exact hz
  by_cases hc0 : (taylor u f).coeff 0 = 0
  · refine ⟨u, ?_, hupos, 1, le_rfl, by omega, by rwa [mul_one]⟩
    have := htrans 0 (by rw [← coeff_zero_eq_eval_zero]; exact hc0)
    rwa [zero_add] at this
  set f₂ := taylor u f with hf₂
  obtain ⟨hI2, hlow2, hr02⟩ := hH2
  -- the direction γ
  set S := (Finset.range r).filter (fun i => f₂.coeff i ≠ 0) with hS
  have hS0 : (0 : ℕ) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0⟩
  obtain ⟨i0, hi0S, hi0⟩ := Finset.exists_mem_eq_inf' ⟨0, hS0⟩
    (fun i => (f₂.coeff i).order / ((r : ℚ) - i))
  have hi0r : i0 < r := Finset.mem_range.1 (Finset.mem_filter.1 hi0S).1
  have hi0ne : f₂.coeff i0 ≠ 0 := (Finset.mem_filter.1 hi0S).2
  set γ : ℚ := (f₂.coeff i0).order / ((r : ℚ) - i0) with hγ
  have hri : ∀ i, i < r → (0 : ℚ) < (r : ℚ) - i := fun i hi => by
    have : (i : ℚ) < r := by exact_mod_cast hi
    linarith
  have hγle : ∀ i, i < r → f₂.coeff i ≠ 0 → γ ≤ (f₂.coeff i).order / ((r : ℚ) - i) :=
    fun i hi hne => hi0 ▸ Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hne⟩)
  have hordpos : ∀ i, i < r → f₂.coeff i ≠ 0 → 0 < (f₂.coeff i).order := fun i hi hne =>
    order_pos_of (hI2 i) (hlow2 i hi) hne
  have hγpos : 0 < γ := div_pos (hordpos i0 hi0r hi0ne) (hri i0 hi0r)
  have hlowγ : ∀ i, i < r → f₂.coeff i ≠ 0 → ((r : ℚ) - i) * γ ≤ (f₂.coeff i).order :=
    fun i hi hne => by
      have := (le_div_iff₀ (hri i hi)).1 (hγle i hi hne)
      linarith
  set μ : ℚ := (r : ℚ) * γ with hμdef
  have hμ : ∀ i q, (f₂.coeff i).coeff q ≠ 0 → μ ≤ q + i * γ := by
    intro i q hq
    have hne : f₂.coeff i ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hq
    have hord : (f₂.coeff i).order ≤ q := HahnSeries.order_le_of_coeff_ne_zero hq
    rcases Nat.lt_or_ge i r with hir | hir
    · have := hlowγ i hir hne
      have h3 : ((r : ℚ) - i) * γ = r * γ - i * γ := by ring
      linarith
    · have h0 : 0 ≤ q := hI2 i q hq
      have hri' : (r : ℚ) ≤ i := by exact_mod_cast hir
      have := mul_le_mul_of_nonneg_right hri' hγpos.le
      linarith
  -- the edge polynomial
  set E := edge f₂ γ μ with hE
  have hEr : E.coeff r ≠ 0 := by
    rw [hE, edge_coeff, show μ - (r : ℚ) * γ = 0 by rw [hμdef]; ring]; exact hr02
  have hEi0 : E.coeff i0 ≠ 0 := by
    rw [hE, edge_coeff, show μ - (i0 : ℚ) * γ = (f₂.coeff i0).order by
      rw [hμdef, hγ]; field_simp [(hri i0 hi0r).ne']]
    exact fun h => hi0ne (HahnSeries.coeff_order_eq_zero.1 h)
  have hEpred : E.coeff (r - 1) = 0 := by
    rw [hE, edge_coeff, hpred]; rfl
  have hEhi : ∀ i, r < i → E.coeff i = 0 := by
    intro i hi
    rw [hE, edge_coeff]
    by_contra h
    have := hI2 i _ h
    have hri' : (r : ℚ) < i := by exact_mod_cast hi
    have := mul_lt_mul_of_pos_right hri' hγpos
    linarith
  have hE0 : E ≠ 0 := fun h => hEr (by rw [h, coeff_zero])
  have hEdeg : E.natDegree ≤ r :=
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => hEhi i (by exact_mod_cast hi)
  obtain ⟨c, hc0, hcroot⟩ := exists_ne_zero_root (show i0 ≠ r by omega) hEi0 hEr
  set s := rootMultiplicity c E with hsdef
  have hs1 : 1 ≤ s := (rootMultiplicity_pos hE0).2 hcroot
  have hsr : s < r := mult_lt_of_coeff_pred_zero hE0 (by omega) hEdeg hEpred hc0
  -- ramification `q = den (N γ)`
  set q : ℕ := ((N : ℚ) * γ).den with hq
  have hqpos : 0 < q := Rat.den_pos _
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hEsym : ∀ i, E.coeff i ≠ 0 → i ≤ r ∧ (q : ℤ) ∣ (r : ℤ) - i := by
    intro i hi
    refine ⟨by by_contra h; exact hi (hEhi i (by omega)), ?_⟩
    rw [hE, edge_coeff] at hi
    obtain ⟨k, hk⟩ := hP2 i _ hi
    apply den_dvd_of_mul_int (k := k)
    have h1 : μ - (i : ℚ) * γ = ((r : ℚ) - i) * γ := by rw [hμdef]; ring
    rw [h1] at hk
    push_cast
    rw [show ((r : ℚ) - i) * ((N : ℚ) * γ) = N * (((r : ℚ) - i) * γ) by ring, hk]
    field_simp
  have hqs : q * s ≤ r := le_trans (card_mul_mult_le hE0 hqpos hEsym hc0) hEdeg
  -- the Newton step
  obtain ⟨hI3, hlow3, hs03⟩ := newton_step hμ c hE0
  have hγM : ∃ k : ℤ, γ = k / ((N * q : ℕ) : ℚ) := ⟨((N : ℚ) * γ).num, by
    rw [← Rat.mul_den_eq_num, ← hq]; push_cast; field_simp⟩
  have hμM : ∃ k : ℤ, μ = k / ((N * q : ℕ) : ℚ) := by
    obtain ⟨k, hk⟩ := hγM
    exact ⟨r * k, by rw [hμdef, hk]; push_cast; ring⟩
  have hP3 : ∀ j, PN (N * q) ((newtonSub f₂ γ μ c).coeff j) :=
    pn_newtonSub (fun i => (hP2 i).mono q hqpos) hγM hμM c
  obtain ⟨w, hw, hwpos, n', hn'1, hn's, hwP⟩ :=
    ih s hsr hs1 (N * q) (Nat.mul_pos hN hqpos) _ hP3 ⟨hI3, hlow3, hs03⟩
  set z := HahnSeries.single γ (1 : K) * (HahnSeries.C c + w) with hz
  have hzr : f₂.eval z = 0 := by
    have := newtonSub_eval f₂ γ μ c w
    rw [hw] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)
  refine ⟨z + u, htrans z hzr, (pos_single_mul hγpos ((Int0.C c).add hwpos.int0)).add hupos,
    q * n', Nat.mul_pos hqpos hn'1, le_trans (Nat.mul_le_mul_left _ hn's) hqs, ?_⟩
  have h1 : PN (N * q * n') z :=
    (((PN.single' hγM 1).mono n' hn'1)).mul ((PN.C _ c).add hwP)
  have h2 : PN (N * q * n') u := by
    have := huP.mono (q * n') (Nat.mul_pos hqpos hn'1); rwa [← mul_assoc] at this
  rw [← mul_assoc]
  exact h1.add h2

/-- **RamBoundN** (OWN statement): a monic `f` of degree `≥ 1` over `HahnSeries ℚ K` with
`(1/N)ℤ`-supported coefficients has a root with support in `(1/(N n))ℤ`, some `1 ≤ n ≤ deg f`. -/
def RamBoundN (K : Type*) [Field K] : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : Polynomial (HahnSeries ℚ K), f.Monic → 1 ≤ f.natDegree →
    (∀ i, PN N (f.coeff i)) → ∃ z : HahnSeries ℚ K, f.eval z = 0 ∧
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ f.natDegree ∧ PN (N * n) z

theorem newtonSub_zero_coeff (f : Polynomial (HahnSeries ℚ K)) (γ μ : ℚ) (j : ℕ) :
    (newtonSub f γ μ 0).coeff j = tcoef f γ μ j := by
  rw [newtonSub_coeff]
  by_cases hj : j < f.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · simp [Nat.choose_eq_zero_of_lt h]
      · simp [zero_pow (show i - j ≠ 0 by omega)]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  · rw [Finset.sum_eq_zero]
    · simp [tcoef, coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega)]
    · intro i hi
      have : i < j := by have := Finset.mem_range.1 hi; omega
      simp [Nat.choose_eq_zero_of_lt this]

/-- **ramification bound `n ≤ deg_y f`** (brief item 2; the sharp bound). -/
theorem ramBoundN [IsAlgClosed K] [CharZero K] : RamBoundN K := by
  intro N hN f hmon hdeg hP
  set m := f.natDegree with hm
  obtain ⟨L, hL⟩ := exists_nat_gt (∑ i ∈ Finset.range m, |(f.coeff i).order|)
  have hordL : ∀ i < m, -(f.coeff i).order < L := by
    intro i hi
    have h1 : |(f.coeff i).order| ≤ ∑ i ∈ Finset.range m, |(f.coeff i).order| :=
      Finset.single_le_sum (f := fun i => |(f.coeff i).order|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hi)
    linarith [neg_le_abs (f.coeff i).order]
  have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  set γ : ℚ := -(L : ℚ) with hγ
  set μ : ℚ := (m : ℚ) * γ with hμ
  set g := newtonSub f γ μ 0 with hg
  have hgq : ∀ j q, (g.coeff j).coeff q = (f.coeff j).coeff (q - ((m : ℚ) - j) * L) := by
    intro j q
    rw [hg, newtonSub_zero_coeff, tcoef_coeff]
    congr 1; rw [hμ, hγ]; ring
  have hf1 : f.coeff m = 1 := hmon.coeff_natDegree
  have hlow : ∀ j < m, Pos (g.coeff j) := by
    intro j hj q hq
    rw [hgq] at hq
    have hord := HahnSeries.order_le_of_coeff_ne_zero hq
    have := hordL j hj
    have hmj : (1 : ℚ) ≤ (m : ℚ) - j := by
      have : (j : ℚ) + 1 ≤ m := by exact_mod_cast hj
      linarith
    nlinarith
  have hI : ∀ j, Int0 (g.coeff j) := by
    intro j
    rcases lt_trichotomy j m with h | h | h
    · exact (hlow j h).int0
    · subst h
      intro q hq
      rw [hgq, hf1, sub_self, zero_mul, sub_zero, ← HahnSeries.single_zero_one,
        HahnSeries.coeff_single] at hq
      split_ifs at hq with h0
      · rw [h0]
      · exact absurd rfl hq
    · intro q hq
      rw [hgq, coeff_eq_zero_of_natDegree_lt h] at hq
      exact absurd rfl hq
  have hgm : (g.coeff m).coeff 0 ≠ 0 := by
    rw [hgq, hf1, sub_self, zero_mul, sub_zero, ← HahnSeries.single_zero_one,
      HahnSeries.coeff_single_same]
    exact one_ne_zero
  have hγN : ∃ k : ℤ, γ = k / (N : ℚ) := ⟨-(L * N : ℤ), by
    rw [hγ]; push_cast; field_simp⟩
  have hμN : ∃ k : ℤ, μ = k / (N : ℚ) := ⟨-(m * L * N : ℤ), by
    rw [hμ, hγ]; push_cast; field_simp⟩
  have hPg : ∀ j, PN N (g.coeff j) := pn_newtonSub hP hγN hμN 0
  obtain ⟨v, hv, _, n, hn1, hnm, hvP⟩ :=
    root_height m hdeg N hN g hPg ⟨hI, fun j hj => (hlow j hj).coeff_zero, hgm⟩
  refine ⟨HahnSeries.single γ 1 * (HahnSeries.C 0 + v), ?_, n, hn1, hnm, ?_⟩
  · have := newtonSub_eval f γ μ 0 v
    rw [← hg, hv] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)
  · refine (PN.single' ⟨-(L * N * n : ℤ), ?_⟩ 1).mul ((PN.C _ 0).add hvP)
    rw [hγ]; push_cast
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp

end W32P43.Own
