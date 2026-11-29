/-
W34-P43b — OWN-track, part 2: the general-support Newton–Puiseux induction.
* `root_heightG`: `Height r f → ∃` root of positive order, for ARBITRARY well-founded rational supports
  (the W32 `root_height` without the `(1/N)ℤ` hypothesis; the only infinite step is `henselG`).
* `heightRoot`: the W33 Prop `W33P43b.Own.HeightRoot K` is a THEOREM (K alg. closed, char 0).
* `edgeHasRoot`: W32-P43's named premise `W32P43.EdgeHasRoot K` (general Hahn coefficients) is a
  THEOREM, via W33's kernel reduction `edgeHasRoot_of_heightRoot`.
* `isAlgClosed_hahn`: `IsAlgClosed (HahnSeries ℚ K)` (MacLane/Kaplansky for value group ℚ, residue
  field algebraically closed of characteristic 0), OWN proof.
* `henselG_needs_h0`: the positive-order hypothesis of `henselG` is load-bearing (counter-witness).
FRESH CODE; no Cureton code; does not import the vendored tree.
-/
import W34P43b.Own.Hensel
import W33P43b.Own.Edge

set_option autoImplicit false

namespace W34P43b.Own

open Polynomial W32P43.Own

variable {K : Type*} [Field K]

/-- **Taylor shift (general supports).** -/
theorem taylor_heightG [CharZero K] {r : ℕ} (hr : 2 ≤ r)
    {f : Polynomial (HahnSeries ℚ K)} (hH : Height r f) :
    ∃ u : HahnSeries ℚ K, Pos u ∧ Height r (taylor u f) ∧ (taylor u f).coeff (r - 1) = 0 := by
  obtain ⟨hI, hlow, hr0⟩ := hH
  have hdI : ∀ k i, Int0 ((hasseDeriv k f).coeff i) := fun k i => int0_hasse hI k i
  have hg0 : ((hasseDeriv (r - 1) f).coeff 0).coeff 0 = 0 := by
    rw [hasseDeriv_coeff, natCast_mul_coeff, zero_add, hlow (r - 1) (by omega), mul_zero]
  have hg1 : ((hasseDeriv (r - 1) f).coeff 1).coeff 0 ≠ 0 := by
    rw [hasseDeriv_coeff, natCast_mul_coeff, show 1 + (r - 1) = r by omega]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne') hr0
  obtain ⟨u, hu, hupos⟩ := henselG (hasseDeriv (r - 1) f) (hdI _) hg0 hg1
  have hred : ∀ n, ((taylor u f).coeff n).coeff 0 = (f.coeff n).coeff 0 := by
    intro n
    rw [taylor_coeff, coeff0_eval (hdI n) hupos.int0, hupos.coeff_zero,
      ← coeff_zero_eq_eval_zero, red_coeff, hasseDeriv_coeff, natCast_mul_coeff, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul]
  refine ⟨u, hupos, ⟨fun i => ?_, fun j hj => ?_, ?_⟩, ?_⟩
  · rw [taylor_coeff]; exact int0_eval (hdI i) hupos.int0
  · rw [hred]; exact hlow j hj
  · rw [hred]; exact hr0
  · rw [taylor_coeff]; exact hu

/-- **general-support Newton–Puiseux (OWN).** -/
theorem root_heightG [IsAlgClosed K] [CharZero K] (r : ℕ) (hr : 1 ≤ r) :
    ∀ f : Polynomial (HahnSeries ℚ K), Height r f →
      ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ Pos w := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  classical
  intro f hH
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    obtain ⟨hI, hlow, h1⟩ := hH
    exact henselG f hI (hlow 0 (by omega)) h1
  obtain ⟨u, hupos, hH2, hpred⟩ := taylor_heightG hr2 hH
  have htrans : ∀ z, (taylor u f).eval z = 0 → f.eval (z + u) = 0 := fun z hz => by
    rw [← taylor_eval]; exact hz
  by_cases hc0 : (taylor u f).coeff 0 = 0
  · refine ⟨u, ?_, hupos⟩
    have := htrans 0 (by rw [← coeff_zero_eq_eval_zero]; exact hc0)
    rwa [zero_add] at this
  set f₂ := taylor u f with hf₂
  obtain ⟨hI2, hlow2, hr02⟩ := hH2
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
  obtain ⟨hI3, hlow3, hs03⟩ := newton_step hμ c hE0
  obtain ⟨w, hw, hwpos⟩ := ih s hsr hs1 _ ⟨hI3, hlow3, hs03⟩
  set z := HahnSeries.single γ (1 : K) * (HahnSeries.C c + w) with hz
  have hzr : f₂.eval z = 0 := by
    have := newtonSub_eval f₂ γ μ c w
    rw [hw] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)
  exact ⟨z + u, htrans z hzr, (pos_single_mul hγpos ((Int0.C c).add hwpos.int0)).add hupos⟩

/-- **the W33 Prop `HeightRoot K` is a theorem** (general well-founded rational supports). -/
theorem heightRoot [IsAlgClosed K] [CharZero K] : W33P43b.Own.HeightRoot K :=
  fun r hr f hH => root_heightG r hr f hH

/-- **W32-P43's named premise `W32P43.EdgeHasRoot K` (general Hahn coefficients) is a theorem.** -/
theorem edgeHasRoot [IsAlgClosed K] [CharZero K] : W32P43.EdgeHasRoot K :=
  W33P43b.Own.edgeHasRoot_of_heightRoot heightRoot

/-- every monic polynomial of positive degree over `HahnSeries ℚ K` has a root -/
theorem exists_root_monic [IsAlgClosed K] [CharZero K] {f : Polynomial (HahnSeries ℚ K)}
    (hm : f.Monic) (hd : 1 ≤ f.natDegree) : ∃ z : HahnSeries ℚ K, f.eval z = 0 := by
  classical
  by_cases hc0 : f.coeff 0 = 0
  · exact ⟨0, by rw [← coeff_zero_eq_eval_zero]; exact hc0⟩
  set d := f.natDegree with hddef
  have hfd : f.coeff d = 1 := hm.coeff_natDegree
  set S := (Finset.range d).filter (fun i => f.coeff i ≠ 0) with hS
  have hS0 : (0 : ℕ) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0⟩
  obtain ⟨i0, hi0S, hi0⟩ := Finset.exists_mem_eq_inf' ⟨0, hS0⟩
    (fun i => (f.coeff i).order / ((d : ℚ) - i))
  have hi0d : i0 < d := Finset.mem_range.1 (Finset.mem_filter.1 hi0S).1
  have hi0ne : f.coeff i0 ≠ 0 := (Finset.mem_filter.1 hi0S).2
  set γ : ℚ := (f.coeff i0).order / ((d : ℚ) - i0) with hγ
  have hdi : ∀ i, i < d → (0 : ℚ) < (d : ℚ) - i := fun i hi => by
    have : (i : ℚ) < d := by exact_mod_cast hi
    linarith
  have hγle : ∀ i, i < d → f.coeff i ≠ 0 → γ ≤ (f.coeff i).order / ((d : ℚ) - i) :=
    fun i hi hne => hi0 ▸ Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hne⟩)
  set μ : ℚ := (d : ℚ) * γ with hμdef
  have hμ : ∀ i q, (f.coeff i).coeff q ≠ 0 → μ ≤ q + i * γ := by
    intro i q hq
    have hne : f.coeff i ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hq
    have hord : (f.coeff i).order ≤ q := HahnSeries.order_le_of_coeff_ne_zero hq
    rcases lt_trichotomy i d with hid | hid | hid
    · have h1 := (le_div_iff₀ (hdi i hid)).1 (hγle i hid hne)
      have h3 : ((d : ℚ) - i) * γ = d * γ - i * γ := by ring
      linarith
    · subst hid
      rw [hfd, ← HahnSeries.single_zero_one] at hq
      have hq0 : q = 0 := by
        by_contra h; exact hq (HahnSeries.coeff_single_of_ne h)
      rw [hq0, hμdef]; ring_nf; exact le_rfl
    · exact absurd (coeff_eq_zero_of_natDegree_lt hid) hne
  set E := edge f γ μ with hE
  have hEd : E.coeff d ≠ 0 := by
    rw [hE, edge_coeff, show μ - (d : ℚ) * γ = 0 by rw [hμdef]; ring, hfd,
      ← HahnSeries.single_zero_one, HahnSeries.coeff_single_same]
    exact one_ne_zero
  have hEi0 : E.coeff i0 ≠ 0 := by
    rw [hE, edge_coeff, show μ - (i0 : ℚ) * γ = (f.coeff i0).order by
      rw [hμdef, hγ]; field_simp [(hdi i0 hi0d).ne']]
    exact fun h => hi0ne (HahnSeries.coeff_order_eq_zero.1 h)
  have hE0 : E ≠ 0 := fun h => hEd (by rw [h, coeff_zero])
  obtain ⟨c, -, hcroot⟩ := exists_ne_zero_root (show i0 ≠ d by omega) hEi0 hEd
  have hs1 : 1 ≤ rootMultiplicity c E := (rootMultiplicity_pos hE0).2 hcroot
  obtain ⟨hI3, hlow3, hs03⟩ := newton_step hμ c hE0
  obtain ⟨w, hw, -⟩ := root_heightG _ hs1 _ ⟨hI3, hlow3, hs03⟩
  refine ⟨HahnSeries.single γ (1 : K) * (HahnSeries.C c + w), ?_⟩
  have := newtonSub_eval f γ μ c w
  rw [hw] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)

/-- **`IsAlgClosed (HahnSeries ℚ K)`** for `K` algebraically closed of characteristic 0 (OWN). -/
theorem isAlgClosed_hahn [IsAlgClosed K] [CharZero K] : IsAlgClosed (HahnSeries ℚ K) :=
  IsAlgClosed.of_exists_root _ fun p hm hirr =>
    exists_root_monic hm (Polynomial.natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr))

/-- **counter-witness**: dropping the positive-order hypothesis on `f₀` makes `henselG` false
(`f = Y - 1`: its only root `1` does not have positive order). -/
theorem henselG_needs_h0 :
    ¬ ∀ f : Polynomial (HahnSeries ℚ K), (∀ i, Int0 (f.coeff i)) → (f.coeff 1).coeff 0 ≠ 0 →
      ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ Pos w := by
  intro h
  have hc : ∀ i, Int0 ((X - Polynomial.C (1 : HahnSeries ℚ K)).coeff i) := by
    intro i
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs
    all_goals (first | exact Int0.zero.sub Int0.zero | exact Int0.one.sub Int0.zero | exact Int0.zero.sub Int0.one | exact Int0.one.sub Int0.one)
  obtain ⟨w, hw, hpos⟩ := h _ hc (by
    rw [coeff_sub, coeff_X_one, coeff_C, if_neg one_ne_zero, sub_zero,
      ← HahnSeries.single_zero_one, HahnSeries.coeff_single_same]
    exact one_ne_zero)
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hw
  have := hpos.coeff_zero
  rw [hw, ← HahnSeries.single_zero_one, HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

end W34P43b.Own

namespace W34P43b.Own

open Polynomial W32P43.Own

variable {K : Type*} [Field K]

/-- **sharpness control**: the `2M` in the second-order Taylor bound `ge_eval_add` cannot be raised
to `3M` (`f = Y²`, `x = 0`, `y = x¹`, `M = 1`). -/
theorem ge_eval_add_not3 :
    ¬ ∀ f : Polynomial (HahnSeries ℚ K), (∀ i, Int0 (f.coeff i)) → ∀ x y : HahnSeries ℚ K,
      Int0 x → ∀ M : ℚ, 0 ≤ M → Ge M y →
        Ge (3 * M) (f.eval (x + y) - f.eval x - (derivative f).eval x * y) := by
  intro h
  have hI : ∀ i, Int0 ((X ^ 2 : Polynomial (HahnSeries ℚ K)).coeff i) := by
    intro i; rw [coeff_X_pow]; split_ifs
    · exact Int0.one
    · exact Int0.zero
  have hy : Ge 1 (HahnSeries.single (1 : ℚ) (1 : K)) := by
    intro q hq
    by_contra hne
    exact hq (HahnSeries.coeff_single_of_ne (by intro h'; subst h'; exact hne le_rfl))
  have := h _ hI 0 (HahnSeries.single 1 1) Int0.zero 1 zero_le_one hy
  have e : (X ^ 2 : Polynomial (HahnSeries ℚ K)).eval (0 + HahnSeries.single 1 1) -
      (X ^ 2 : Polynomial (HahnSeries ℚ K)).eval 0 -
      (derivative (X ^ 2 : Polynomial (HahnSeries ℚ K))).eval 0 * HahnSeries.single 1 1 =
      HahnSeries.single 2 1 := by
    simp only [eval_pow, eval_X, zero_add, derivative_X_pow, eval_mul, eval_C, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [sq, HahnSeries.single_mul_single, mul_one]
    norm_num
  rw [e] at this
  have h2 := this 2 (by rw [HahnSeries.coeff_single_same]; exact one_ne_zero)
  norm_num at h2

end W34P43b.Own
