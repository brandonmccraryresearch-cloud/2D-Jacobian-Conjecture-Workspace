import W32P43b.Own.Root
set_option autoImplicit false
open Polynomial W32P43.Own
namespace W32P43bP
variable {K : Type*} [Field K]
-- PLANT QB: ramBoundN proof text with n ≤ f.natDegree replaced by n < f.natDegree
theorem qb [IsAlgClosed K] [CharZero K] :
    ∀ N : ℕ, 0 < N → ∀ f : Polynomial (HahnSeries ℚ K), f.Monic → 1 ≤ f.natDegree →
      (∀ i, PN N (f.coeff i)) → ∃ z : HahnSeries ℚ K, f.eval z = 0 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n < f.natDegree ∧ PN (N * n) z := by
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

end W32P43bP
