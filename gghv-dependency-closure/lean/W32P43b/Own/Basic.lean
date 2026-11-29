/-
W32-P43b — OWN-track Newton–Puiseux, part 1: support predicates on `HahnSeries ℚ K`, the
reduction `coeff 0`, and the embedding `K⟦t⟧ → HahnSeries ℚ K`, `t ↦ x^{1/N}`.
FRESH CODE, written from scratch (Brandon 2026-11-28 21:00 CST, OWN milestone): no code copied
from Cureton's Puiseux tree, and this file does not import it.
-/
import Mathlib

set_option autoImplicit false

namespace W32P43.Own

open Polynomial

variable {K : Type*} [Field K]

/-- support in `(1/N)ℤ` -/
def PN (N : ℕ) (a : HahnSeries ℚ K) : Prop := ∀ q : ℚ, a.coeff q ≠ 0 → ∃ k : ℤ, q = k / N

/-- support in `[0, ∞)` (integral) -/
def Int0 (a : HahnSeries ℚ K) : Prop := ∀ q : ℚ, a.coeff q ≠ 0 → 0 ≤ q

/-- support in `(0, ∞)` (positive order) -/
def Pos (a : HahnSeries ℚ K) : Prop := ∀ q : ℚ, a.coeff q ≠ 0 → 0 < q

theorem coeff_mul_ne {a b : HahnSeries ℚ K} {q : ℚ} (h : (a * b).coeff q ≠ 0) :
    ∃ q₁ q₂ : ℚ, a.coeff q₁ ≠ 0 ∧ b.coeff q₂ ≠ 0 ∧ q₁ + q₂ = q := by
  have hs : q ∈ (a * b).support := h
  obtain ⟨q₁, h₁, q₂, h₂, he⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hs)
  exact ⟨q₁, q₂, h₁, h₂, he⟩

theorem coeff_add_ne {a b : HahnSeries ℚ K} {q : ℚ} (h : (a + b).coeff q ≠ 0) :
    a.coeff q ≠ 0 ∨ b.coeff q ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact h (by rw [HahnSeries.coeff_add, hc.1, hc.2, add_zero])

/-! ### `Int0` and `Pos` -/

theorem Int0.zero : Int0 (0 : HahnSeries ℚ K) := fun q h => absurd rfl h

theorem Int0.add {a b : HahnSeries ℚ K} (ha : Int0 a) (hb : Int0 b) : Int0 (a + b) := fun q h =>
  (coeff_add_ne h).elim (ha q) (hb q)

theorem Int0.neg {a : HahnSeries ℚ K} (ha : Int0 a) : Int0 (-a) := fun q h =>
  ha q (by rwa [HahnSeries.coeff_neg, neg_ne_zero] at h)

theorem Int0.sub {a b : HahnSeries ℚ K} (ha : Int0 a) (hb : Int0 b) : Int0 (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem Int0.mul {a b : HahnSeries ℚ K} (ha : Int0 a) (hb : Int0 b) : Int0 (a * b) := fun q h => by
  obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
  linarith [ha q₁ h₁, hb q₂ h₂]

theorem Int0.single {s : ℚ} (hs : 0 ≤ s) (r : K) : Int0 (HahnSeries.single s r) := fun q h => by
  by_cases hq : q = s
  · rw [hq]; exact hs
  · exact absurd (HahnSeries.coeff_single_of_ne hq) h

theorem Int0.C (r : K) : Int0 (HahnSeries.C r : HahnSeries ℚ K) := by
  rw [HahnSeries.C_apply]; exact Int0.single le_rfl r

theorem Int0.one : Int0 (1 : HahnSeries ℚ K) := by
  rw [← HahnSeries.single_zero_one]; exact Int0.single le_rfl 1

theorem Int0.pow {a : HahnSeries ℚ K} (ha : Int0 a) (n : ℕ) : Int0 (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Int0.one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Int0.sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℚ K) (h : ∀ i ∈ s, Int0 (f i)) :
    Int0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Int0.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Pos.int0 {a : HahnSeries ℚ K} (ha : Pos a) : Int0 a := fun q h => (ha q h).le

theorem Pos.coeff_zero {a : HahnSeries ℚ K} (ha : Pos a) : a.coeff 0 = 0 := by
  by_contra h; exact lt_irrefl _ (ha 0 h)

theorem Pos.add {a b : HahnSeries ℚ K} (ha : Pos a) (hb : Pos b) : Pos (a + b) := fun q h =>
  (coeff_add_ne h).elim (ha q) (hb q)

theorem Pos.mul {a b : HahnSeries ℚ K} (ha : Pos a) (hb : Int0 b) : Pos (a * b) := fun q h => by
  obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
  linarith [ha q₁ h₁, hb q₂ h₂]

/-- an integral series minus its constant term has positive order -/
theorem pos_sub_C {a : HahnSeries ℚ K} (ha : Int0 a) : Pos (a - HahnSeries.C (a.coeff 0)) :=
  fun q h => by
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single] at h
    rcases lt_or_eq_of_le (ha q (by
      intro h0; split_ifs at h with hq
      · subst hq; exact h (sub_self _)
      · exact h (by rw [h0, sub_zero]))) with hlt | heq
    · exact hlt
    · subst heq; simp at h

theorem pos_iff {a : HahnSeries ℚ K} : Pos a ↔ Int0 a ∧ a.coeff 0 = 0 := by
  constructor
  · intro h; exact ⟨h.int0, h.coeff_zero⟩
  · rintro ⟨h1, h2⟩ q hq
    rcases lt_or_eq_of_le (h1 q hq) with h | h
    · exact h
    · subst h; exact absurd h2 hq

/-- **reduction is multiplicative on integral series** -/
theorem coeff0_mul {a b : HahnSeries ℚ K} (ha : Int0 a) (hb : Int0 b) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  have hdec : a = HahnSeries.C (a.coeff 0) + (a - HahnSeries.C (a.coeff 0)) := by ring
  have hp : Pos ((a - HahnSeries.C (a.coeff 0)) * b) := (pos_sub_C ha).mul hb
  conv_lhs => rw [hdec, add_mul]
  rw [HahnSeries.coeff_add, hp.coeff_zero, add_zero, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

theorem coeff0_pow {a : HahnSeries ℚ K} (ha : Int0 a) (n : ℕ) :
    (a ^ n).coeff 0 = a.coeff 0 ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single_same]
  | succ n ih => rw [pow_succ, coeff0_mul (ha.pow n) ha, ih, pow_succ]

/-! ### reduction of a polynomial -/

/-- the reduction `Σ (coeff₀ aᵢ) Yⁱ ∈ K[Y]` of `f = Σ aᵢ Yⁱ` -/
noncomputable def red (f : Polynomial (HahnSeries ℚ K)) : K[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i ((f.coeff i).coeff 0)

theorem red_coeff (f : Polynomial (HahnSeries ℚ K)) (j : ℕ) :
    (red f).coeff j = (f.coeff j).coeff 0 := by
  unfold red
  rw [finset_sum_coeff]
  by_cases hj : j < f.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rfl
    · intro b hb; rw [coeff_monomial, if_neg]; intro h; subst h; exact hj (Finset.mem_range.1 hb)

theorem red_natDegree_lt (f : Polynomial (HahnSeries ℚ K)) : (red f).natDegree < f.natDegree + 1 := by
  rw [Nat.lt_succ_iff]
  apply natDegree_le_iff_coeff_eq_zero.2
  intro j hj
  rw [red_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj)]
  rfl

/-- **reduction commutes with evaluation** on integral data -/
theorem coeff0_eval {f : Polynomial (HahnSeries ℚ K)} (hf : ∀ i, Int0 (f.coeff i))
    {w : HahnSeries ℚ K} (hw : Int0 w) : (f.eval w).coeff 0 = (red f).eval (w.coeff 0) := by
  rw [eval_eq_sum_range, eval_eq_sum_range' (red_natDegree_lt f), HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff0_mul (hf i) (hw.pow i), coeff0_pow hw, red_coeff]

theorem int0_eval {f : Polynomial (HahnSeries ℚ K)} (hf : ∀ i, Int0 (f.coeff i))
    {w : HahnSeries ℚ K} (hw : Int0 w) : Int0 (f.eval w) := by
  rw [eval_eq_sum_range]
  exact Int0.sum _ _ fun i _ => (hf i).mul (hw.pow i)

/-! ### `PN` -/

theorem PN.zero (N : ℕ) : PN N (0 : HahnSeries ℚ K) := fun q h => absurd rfl h

theorem PN.add {N : ℕ} {a b : HahnSeries ℚ K} (ha : PN N a) (hb : PN N b) : PN N (a + b) :=
  fun q h => (coeff_add_ne h).elim (ha q) (hb q)

theorem PN.neg {N : ℕ} {a : HahnSeries ℚ K} (ha : PN N a) : PN N (-a) := fun q h =>
  ha q (by rwa [HahnSeries.coeff_neg, neg_ne_zero] at h)

theorem PN.sub {N : ℕ} {a b : HahnSeries ℚ K} (ha : PN N a) (hb : PN N b) : PN N (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem PN.mul {N : ℕ} {a b : HahnSeries ℚ K} (ha : PN N a) (hb : PN N b) : PN N (a * b) :=
  fun q h => by
    obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := coeff_mul_ne h
    obtain ⟨k₁, rfl⟩ := ha q₁ h₁
    obtain ⟨k₂, rfl⟩ := hb q₂ h₂
    exact ⟨k₁ + k₂, by push_cast; ring⟩

theorem PN.single {N : ℕ} (k : ℤ) (r : K) : PN N (HahnSeries.single ((k : ℚ) / N) r) := fun q h => by
  by_cases hq : q = (k : ℚ) / N
  · exact ⟨k, hq⟩
  · exact absurd (HahnSeries.coeff_single_of_ne hq) h

theorem PN.single' {N : ℕ} {s : ℚ} (hs : ∃ k : ℤ, s = k / N) (r : K) :
    PN N (HahnSeries.single s r) := by
  obtain ⟨k, rfl⟩ := hs; exact PN.single k r

theorem PN.C (N : ℕ) (r : K) : PN N (HahnSeries.C r : HahnSeries ℚ K) := by
  rw [HahnSeries.C_apply]; exact PN.single' ⟨0, by simp⟩ r

theorem PN.one (N : ℕ) : PN N (1 : HahnSeries ℚ K) := by
  rw [← HahnSeries.single_zero_one]; exact PN.single' ⟨0, by simp⟩ 1

theorem PN.pow {N : ℕ} {a : HahnSeries ℚ K} (ha : PN N a) (n : ℕ) : PN N (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact PN.one N
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem PN.sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℚ K) (h : ∀ i ∈ s, PN N (f i)) :
    PN N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PN.zero N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PN.mono {N : ℕ} {a : HahnSeries ℚ K} (ha : PN N a) (m : ℕ) (hm : 0 < m) : PN (N * m) a :=
  fun q h => by
    obtain ⟨k, rfl⟩ := ha q h
    refine ⟨k * m, ?_⟩
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    rw [mul_div_mul_right _ _ this]

theorem pn_eval {N : ℕ} {f : Polynomial (HahnSeries ℚ K)} (hf : ∀ i, PN N (f.coeff i))
    {w : HahnSeries ℚ K} (hw : PN N w) : PN N (f.eval w) := by
  rw [eval_eq_sum_range]
  exact PN.sum _ _ fun i _ => (hf i).mul (hw.pow i)

/-! ### the embedding `K⟦t⟧ → HahnSeries ℚ K`, `t ↦ x^{1/N}` -/

/-- `n ↦ n / N` as an additive map `ℕ →+ ℚ` -/
def scaleN (N : ℕ) : ℕ →+ ℚ where
  toFun n := (n : ℚ) / N
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem scaleN_inj {N : ℕ} (hN : 0 < N) : Function.Injective (scaleN N) := fun a b h => by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [scaleN, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  exact_mod_cast (div_left_inj' hN').1 h

theorem scaleN_le {N : ℕ} (hN : 0 < N) (a b : ℕ) : scaleN N a ≤ scaleN N b ↔ a ≤ b := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  simp only [scaleN, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [div_le_div_iff_of_pos_right hN']
  exact Nat.cast_le

/-- `ι_N : K⟦t⟧ →+* HahnSeries ℚ K`, `t ↦ x^{1/N}` -/
noncomputable def iota (N : ℕ) (hN : 0 < N) : PowerSeries K →+* HahnSeries ℚ K :=
  (HahnSeries.embDomainRingHom (scaleN N) (scaleN_inj hN) (scaleN_le hN)).comp
    (HahnSeries.toPowerSeries (R := K)).symm.toRingHom

theorem iota_coeff_scale {N : ℕ} (hN : 0 < N) (b : PowerSeries K) (n : ℕ) :
    (iota N hN b).coeff ((n : ℚ) / N) = PowerSeries.coeff n b := by
  have h := HahnSeries.embDomain_coeff (f := ⟨⟨scaleN N, scaleN_inj hN⟩, scaleN_le hN _ _⟩)
    (x := (HahnSeries.toPowerSeries (R := K)).symm b) (a := n)
  rw [HahnSeries.coeff_toPowerSeries_symm] at h
  exact h

theorem iota_coeff_ne {N : ℕ} (hN : 0 < N) (b : PowerSeries K) {q : ℚ}
    (h : (iota N hN b).coeff q ≠ 0) : ∃ n : ℕ, q = (n : ℚ) / N ∧ PowerSeries.coeff n b ≠ 0 := by
  have hs : q ∈ (HahnSeries.embDomain (⟨⟨scaleN N, scaleN_inj hN⟩, scaleN_le hN _ _⟩ : ℕ ↪o ℚ)
      ((HahnSeries.toPowerSeries (R := K)).symm b)).support := h
  obtain ⟨n, hn, rfl⟩ := HahnSeries.support_embDomain_subset hs
  refine ⟨n, rfl, ?_⟩
  have : ((HahnSeries.toPowerSeries (R := K)).symm b).coeff n ≠ 0 := hn
  rwa [HahnSeries.coeff_toPowerSeries_symm] at this

/-- the preimage of an integral `(1/N)ℤ`-supported series -/
noncomputable def pre (N : ℕ) (a : HahnSeries ℚ K) : PowerSeries K :=
  PowerSeries.mk fun n => a.coeff ((n : ℚ) / N)

theorem iota_pre {N : ℕ} (hN : 0 < N) {a : HahnSeries ℚ K} (hP : PN N a) (hI : Int0 a) :
    iota N hN (pre N a) = a := by
  ext q
  by_cases hq : ∃ n : ℕ, q = (n : ℚ) / N
  · obtain ⟨n, rfl⟩ := hq
    rw [iota_coeff_scale, pre, PowerSeries.coeff_mk]
  · have h1 : a.coeff q = 0 := by
      by_contra h
      obtain ⟨k, rfl⟩ := hP q h
      have hk : 0 ≤ k := by
        have := hI _ h
        have hN' : (0 : ℚ) < N := by exact_mod_cast hN
        have : (0 : ℚ) ≤ k := by
          by_contra hc; push_neg at hc
          exact absurd this (not_le.2 (div_neg_of_neg_of_pos hc hN'))
        exact_mod_cast this
      exact hq ⟨k.toNat, by rw [show ((k.toNat : ℕ) : ℚ) = (k : ℚ) by exact_mod_cast Int.toNat_of_nonneg hk]⟩
    rw [h1]
    by_contra h
    obtain ⟨n, hn, _⟩ := iota_coeff_ne hN _ h
    exact hq ⟨n, hn⟩

theorem pre_zero (N : ℕ) : pre N (0 : HahnSeries ℚ K) = 0 := by
  ext n; simp [pre]

theorem constantCoeff_pre (N : ℕ) (a : HahnSeries ℚ K) :
    PowerSeries.constantCoeff (pre N a) = a.coeff 0 := by
  rw [pre, PowerSeries.constantCoeff_mk]; simp

theorem pn_iota {N : ℕ} (hN : 0 < N) (b : PowerSeries K) : PN N (iota N hN b) := fun q h => by
  obtain ⟨n, rfl, _⟩ := iota_coeff_ne hN b h
  exact ⟨n, by push_cast; rfl⟩

theorem pos_iota {N : ℕ} (hN : 0 < N) {b : PowerSeries K} (hb : PowerSeries.constantCoeff b = 0) :
    Pos (iota N hN b) := fun q h => by
  obtain ⟨n, rfl, hn⟩ := iota_coeff_ne hN b h
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hb] at hn; exact absurd rfl hn
  · have : (0 : ℚ) < n := by exact_mod_cast h0
    have hN' : (0 : ℚ) < N := by exact_mod_cast hN
    exact div_pos this hN'

end W32P43.Own
