/-
W34-P43b — OWN-track, part 1: Hensel's lemma (simple residual root) for the valuation ring of the
FULL Hahn field `HahnSeries ℚ K` — arbitrary well-founded rational supports, unbounded denominators
allowed (no `(1/N)ℤ` hypothesis anywhere).

Method (written from scratch): quadratic Newton iteration `w ↦ w - f(w)/f'(w)` from `w = 0`; the
exponent bound of `f(wₙ)` doubles (`2ⁿ c`, `c = ord f(0) > 0`), and since `ℚ` is archimedean these
bounds are unbounded, so an ω-indexed limit suffices (no transfinite induction).  The limit is built
coefficientwise (`exists_lim`); its support is well-founded because below any bound it lies inside the
support of a single iterate.

FRESH CODE (Brandon 2026-11-28 21:00 CST, OWN milestone): no Cureton code is copied and this file
does not import the vendored Puiseux tree.  It imports only the OWN W32 files.
-/
import W32P43b.Own.Root

set_option autoImplicit false

namespace W34P43b.Own

open Polynomial W32P43.Own

variable {K : Type*} [Field K]

/-! ### exponent lower bounds -/

/-- every exponent in the support of `a` is `≥ M` -/
def Ge (M : ℚ) (a : HahnSeries ℚ K) : Prop := ∀ q : ℚ, a.coeff q ≠ 0 → M ≤ q

theorem Ge.zero (M : ℚ) : Ge M (0 : HahnSeries ℚ K) := fun _ h => absurd rfl h

theorem Ge.add {M : ℚ} {a b : HahnSeries ℚ K} (ha : Ge M a) (hb : Ge M b) : Ge M (a + b) :=
  fun q h => (coeff_add_ne h).elim (ha q) (hb q)

theorem Ge.neg {M : ℚ} {a : HahnSeries ℚ K} (ha : Ge M a) : Ge M (-a) := fun q h =>
  ha q (by rwa [HahnSeries.coeff_neg, neg_ne_zero] at h)

theorem Ge.sub {M : ℚ} {a b : HahnSeries ℚ K} (ha : Ge M a) (hb : Ge M b) : Ge M (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem Ge.mul {M M' : ℚ} {a b : HahnSeries ℚ K} (ha : Ge M a) (hb : Ge M' b) :
    Ge (M + M') (a * b) := fun q h => by
  obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
  linarith [ha q₁ h₁, hb q₂ h₂]

theorem Ge.int0_mul {M : ℚ} {a b : HahnSeries ℚ K} (ha : Int0 a) (hb : Ge M b) :
    Ge M (a * b) := fun q h => by
  obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
  linarith [ha q₁ h₁, hb q₂ h₂]

theorem Ge.mul_int0 {M : ℚ} {a b : HahnSeries ℚ K} (ha : Ge M a) (hb : Int0 b) :
    Ge M (a * b) := fun q h => by
  obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
  linarith [ha q₁ h₁, hb q₂ h₂]

theorem Ge.mono {M M' : ℚ} {a : HahnSeries ℚ K} (ha : Ge M a) (h : M' ≤ M) : Ge M' a :=
  fun q hq => le_trans h (ha q hq)

theorem Ge.int0 {M : ℚ} (hM : 0 ≤ M) {a : HahnSeries ℚ K} (ha : Ge M a) : Int0 a :=
  fun q h => le_trans hM (ha q h)

theorem Ge.pos {M : ℚ} (hM : 0 < M) {a : HahnSeries ℚ K} (ha : Ge M a) : Pos a :=
  fun q h => lt_of_lt_of_le hM (ha q h)

theorem Ge.pow {M : ℚ} {a : HahnSeries ℚ K} (ha : Ge M a) (n : ℕ) : Ge ((n : ℚ) * M) (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Int0.one
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul ha).mono (le_of_eq (by push_cast; ring))

theorem Ge.sum {M : ℚ} {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℚ K)
    (h : ∀ i ∈ s, Ge M (f i)) : Ge M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Ge.zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- a series all of whose exponents exceed every member of an unbounded family is `0` -/
theorem eq_zero_of_ge {a : HahnSeries ℚ K} (B : ℕ → ℚ) (hB : ∀ q : ℚ, ∃ n, q < B n)
    (h : ∀ n, Ge (B n) a) : a = 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := hB a.order
  have := h n a.order (by rwa [Ne, HahnSeries.coeff_order_eq_zero])
  linarith

/-! ### the coefficientwise limit -/

/-- **ω-limit.** A sequence whose coefficients below `B n` are frozen from step `n` on, with `B`
monotone and unbounded, has a limit in `HahnSeries ℚ K` agreeing with `wₙ` below `B n`. -/
theorem exists_lim (w : ℕ → HahnSeries ℚ K) (B : ℕ → ℚ) (hBm : Monotone B)
    (hB : ∀ q : ℚ, ∃ n, q < B n)
    (hstab : ∀ n q, q < B n → (w (n + 1)).coeff q = (w n).coeff q) :
    ∃ L : HahnSeries ℚ K, ∀ n q, q < B n → L.coeff q = (w n).coeff q := by
  classical
  have hst : ∀ n m, n ≤ m → ∀ q, q < B n → (w m).coeff q = (w n).coeff q := by
    intro n m hnm q hq
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [hstab m q (lt_of_lt_of_le hq (hBm hnm)), ih]
  let N : ℚ → ℕ := fun q => Nat.find (hB q)
  let c : ℚ → K := fun q => (w (N q)).coeff q
  have hc : ∀ n q, q < B n → c q = (w n).coeff q := by
    intro n q hq
    have h1 : q < B (N q) := Nat.find_spec (hB q)
    have h2 : N q ≤ n := Nat.find_min' (hB q) hq
    exact (hst (N q) n h2 q h1).symm
  have hwf : (Function.support c).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro g hg hmem
    obtain ⟨n, hn⟩ := hB (g 0)
    have hsub : ∀ k, g k ∈ (w n).support := by
      intro k
      have hk : g k < B n := lt_of_le_of_lt (hg.antitone (Nat.zero_le k)) hn
      have h3 : c (g k) ≠ 0 := hmem k
      rw [hc n _ hk] at h3
      exact (HahnSeries.mem_support _ _).2 h3
    exact (Set.isWF_iff_no_descending_seq.1 (w n).isWF_support) g hg hsub
  exact ⟨{ coeff := c, isPWO_support' := hwf.isPWO }, fun n q hq => hc n q hq⟩

/-! ### Taylor estimates over the integral subring -/

theorem int0_hasse {f : Polynomial (HahnSeries ℚ K)} (hI : ∀ i, Int0 (f.coeff i)) (k i : ℕ) :
    Int0 ((hasseDeriv k f).coeff i) := by
  rw [hasseDeriv_coeff]; exact (int0_natCast _).mul (hI _)

/-- `f(x+y) = Σ_{i < deg f + 2} (Dⁱf)(x) yⁱ` (Hasse derivatives) -/
theorem eval_add_sum (f : Polynomial (HahnSeries ℚ K)) (x y : HahnSeries ℚ K) :
    f.eval (x + y) =
      ∑ i ∈ Finset.range (f.natDegree + 2), (hasseDeriv i f).eval x * y ^ i := by
  rw [add_comm, ← taylor_eval,
    eval_eq_sum_range' (n := f.natDegree + 2) (by rw [natDegree_taylor]; omega)]
  exact Finset.sum_congr rfl fun i _ => by rw [taylor_coeff]

/-- **second-order Taylor bound.** Integral coefficients, `x` integral, exponents of `y` at least
`M ≥ 0`: the exponents of `f(x+y) - f(x) - f'(x)y` are `≥ 2M` and those of `f(x+y) - f(x)` are
`≥ M`. -/
theorem ge_eval_add {f : Polynomial (HahnSeries ℚ K)} (hI : ∀ i, Int0 (f.coeff i))
    {x y : HahnSeries ℚ K} (hx : Int0 x) {M : ℚ} (hM : 0 ≤ M) (hy : Ge M y) :
    Ge (2 * M) (f.eval (x + y) - f.eval x - (derivative f).eval x * y) ∧
      Ge M (f.eval (x + y) - f.eval x) := by
  have hsum := eval_add_sum f x y
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  set S := ∑ i ∈ Finset.range f.natDegree, (hasseDeriv (i + 1 + 1) f).eval x * y ^ (i + 1 + 1)
    with hSdef
  have hH : ∀ i, Int0 ((hasseDeriv i f).eval x) := fun i => int0_eval (int0_hasse hI i) hx
  have hS : Ge (2 * M) S := Ge.sum _ _ fun i _ => by
    have h1 := Ge.int0_mul (hH (i + 1 + 1)) (hy.pow (i + 1 + 1))
    refine h1.mono ?_
    have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
    push_cast
    nlinarith
  have h0 : (hasseDeriv 0 f).eval x * y ^ 0 = f.eval x := by
    rw [hasseDeriv_zero', pow_zero, mul_one]
  have h1 : (hasseDeriv (0 + 1) f).eval x * y ^ (0 + 1) = (derivative f).eval x * y := by
    rw [zero_add, pow_one, hasseDeriv_one']
  rw [h0, h1] at hsum
  have e1 : f.eval (x + y) - f.eval x - (derivative f).eval x * y = S := by
    rw [hsum]; ring
  have e2 : f.eval (x + y) - f.eval x = S + (derivative f).eval x * y := by
    rw [hsum]; ring
  have hD : Int0 ((derivative f).eval x) := by rw [← hasseDeriv_one']; exact hH 1
  refine ⟨by rw [e1]; exact hS, ?_⟩
  rw [e2]
  exact (hS.mono (by linarith)).add (Ge.int0_mul hD hy)

/-- the inverse of an integral unit (nonzero constant term) is integral -/
theorem int0_inv {D : HahnSeries ℚ K} (hD : Int0 D) (h0 : D.coeff 0 ≠ 0) : Int0 D⁻¹ := by
  have hD0 : D ≠ 0 := fun h => h0 (by rw [h]; rfl)
  have hle : D.order ≤ 0 := HahnSeries.order_le_of_coeff_ne_zero h0
  have hge : 0 ≤ D.order := hD _ (by rwa [Ne, HahnSeries.coeff_order_eq_zero])
  have hinv0 : D⁻¹ ≠ 0 := inv_ne_zero hD0
  have h1 : (D * D⁻¹).order = D.order + D⁻¹.order := HahnSeries.order_mul hD0 hinv0
  rw [mul_inv_cancel₀ hD0, HahnSeries.order_one] at h1
  intro q hq
  have h2 := HahnSeries.order_le_of_coeff_ne_zero hq
  linarith

/-! ### Hensel -/

/-- one Newton step -/
noncomputable def nstep (f : Polynomial (HahnSeries ℚ K)) (v : HahnSeries ℚ K) : HahnSeries ℚ K :=
  v + -(f.eval v) * ((derivative f).eval v)⁻¹

/-- **Hensel for the full Hahn field (OWN).** Integral coefficients, `f₀` of positive order and `f₁`
of order `0` (simple residual root `0`): `f` has a root of positive order.  NO bounded-denominator
hypothesis. -/
theorem henselG (f : Polynomial (HahnSeries ℚ K)) (hI : ∀ i, Int0 (f.coeff i))
    (h0 : (f.coeff 0).coeff 0 = 0) (h1 : (f.coeff 1).coeff 0 ≠ 0) :
    ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ Pos w := by
  classical
  by_cases ha0 : f.coeff 0 = 0
  · exact ⟨0, by rw [← coeff_zero_eq_eval_zero, ha0], fun q h => absurd rfl h⟩
  set c : ℚ := (f.coeff 0).order with hcdef
  have hc : 0 < c := order_pos_of (hI 0) h0 ha0
  set B : ℕ → ℚ := fun n => (2 : ℚ) ^ n * c with hBdef
  have hBpos : ∀ n, 0 < B n := fun n => mul_pos (pow_pos (by norm_num) n) hc
  set w : ℕ → HahnSeries ℚ K := fun n => (nstep f)^[n] 0 with hwdef
  have hws : ∀ n, w (n + 1) = nstep f (w n) := fun n => by
    simp only [hwdef]; rw [Function.iterate_succ_apply']
  -- the derivative is an integral unit at any positive-order point
  have hDI : ∀ v : HahnSeries ℚ K, Int0 v → Int0 ((derivative f).eval v) := fun v hv => by
    rw [← hasseDeriv_one']; exact int0_eval (int0_hasse hI 1) hv
  have hD0 : ∀ v : HahnSeries ℚ K, Pos v → ((derivative f).eval v).coeff 0 ≠ 0 := fun v hv => by
    rw [← hasseDeriv_one', coeff0_eval (int0_hasse hI 1) hv.int0, hv.coeff_zero,
      ← coeff_zero_eq_eval_zero, red_coeff, hasseDeriv_coeff, natCast_mul_coeff, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul]
    exact h1
  -- invariant
  have hinv : ∀ n, Pos (w n) ∧ Ge (B n) (f.eval (w n)) ∧
      Ge (B n) (w (n + 1) - w n) := by
    intro n
    induction n with
    | zero =>
      have hw0 : w 0 = 0 := rfl
      have hge0 : Ge (B 0) (f.eval (w 0)) := by
        rw [hw0, ← coeff_zero_eq_eval_zero]
        intro q hq
        simp only [hBdef, pow_zero, one_mul]
        exact HahnSeries.order_le_of_coeff_ne_zero hq
      refine ⟨by rw [hw0]; exact fun q h => absurd rfl h, hge0, ?_⟩
      rw [hws, nstep, add_sub_cancel_left]
      exact hge0.neg.mul_int0 (int0_inv (hDI _ (by rw [hw0]; exact Int0.zero))
        (hD0 _ (by rw [hw0]; exact fun q h => absurd rfl h)))
    | succ n ih =>
      obtain ⟨hpos, hge, hdiff⟩ := ih
      set v := w n with hv
      set D := (derivative f).eval v with hDdef
      have hDinv : Int0 D⁻¹ := int0_inv (hDI v hpos.int0) (hD0 v hpos)
      have hDne : D ≠ 0 := fun h => hD0 v hpos (by rw [← hDdef, h]; rfl)
      set δ := -(f.eval v) * D⁻¹ with hδ
      have hδge : Ge (B n) δ := hge.neg.mul_int0 hDinv
      have hw1 : w (n + 1) = v + δ := by rw [hws, nstep]
      have hpos1 : Pos (w (n + 1)) := by rw [hw1]; exact hpos.add (hδge.pos (hBpos n))
      obtain ⟨hT2, -⟩ := ge_eval_add hI hpos.int0 (hBpos n).le hδge
      have hlin : f.eval v + D * δ = 0 := by
        rw [hδ]; field_simp; ring
      have hge1 : Ge (B (n + 1)) (f.eval (w (n + 1))) := by
        have e : f.eval (w (n + 1)) = f.eval (v + δ) - f.eval v - D * δ := by
          rw [hw1]; linear_combination hlin
        rw [e]
        refine hT2.mono (le_of_eq ?_)
        simp only [hBdef, pow_succ]; ring
      refine ⟨hpos1, hge1, ?_⟩
      have hDI1 : Int0 ((derivative f).eval (w (n + 1)))⁻¹ :=
        int0_inv (hDI _ hpos1.int0) (hD0 _ hpos1)
      rw [hws (n + 1), nstep, add_sub_cancel_left]
      exact hge1.neg.mul_int0 hDI1
  -- the limit
  have hBm : Monotone B := fun a b hab => by
    simp only [hBdef]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hc.le
  have hBu : ∀ q : ℚ, ∃ n, q < B n := fun q => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (q / c) (by norm_num : (1 : ℚ) < 2)
    exact ⟨n, by simp only [hBdef]; exact (div_lt_iff₀ hc).1 hn⟩
  have hstab : ∀ n q, q < B n → (w (n + 1)).coeff q = (w n).coeff q := by
    intro n q hq
    by_contra hne
    have h3 : (w (n + 1) - w n).coeff q ≠ 0 := by
      rw [HahnSeries.coeff_sub]; exact sub_ne_zero.2 hne
    exact absurd ((hinv n).2.2 q h3) (not_le.2 hq)
  obtain ⟨L, hL⟩ := exists_lim w B hBm hBu hstab
  have hLge : ∀ n, Ge (B n) (L - w n) := fun n q hq => by
    by_contra h
    exact hq (by rw [HahnSeries.coeff_sub, hL n q (not_le.1 h), sub_self])
  have hfL : ∀ n, Ge (B n) (f.eval L) := fun n => by
    obtain ⟨-, hT1⟩ := ge_eval_add hI (hinv n).1.int0 (hBpos n).le (hLge n)
    rw [add_sub_cancel] at hT1
    have := hT1.add (hinv n).2.1
    rwa [sub_add_cancel] at this
  refine ⟨L, eq_zero_of_ge B hBu hfL, ?_⟩
  have h00 : L - w 0 = L := by
    have : w 0 = 0 := rfl
    rw [this, sub_zero]
  have := (hLge 0).pos (hBpos 0)
  rwa [h00] at this

end W34P43b.Own
