/-
W32-P43b — OWN-track Newton–Puiseux, part 6 (brief items 2–3): the named Props of W32-P43
`W32P43.RamBound` (PROVED, literally as stated in `W32P43.Corner`) and `EdgeHasRoot` in its
Puiseux-coefficient form `EdgeHasRootP` (PROVED).  The general-Hahn `W32P43.EdgeHasRoot` (arbitrary
well-founded rational supports) is NOT derived here: it needs the algebraic closedness of the full
Hahn field (Kaplansky/MacLane), which finite-ramification Newton–Puiseux does not give.
Plus a non-vacuity witness.  FRESH CODE (no Cureton code; does not import the vendored tree).
-/
import W32P43b.Own.Root
import W32P43.Corner

set_option autoImplicit false

namespace W32P43.Own

open Polynomial W32P43.Newton

variable {K : Type*} [Field K]

/-- **`W32P43.RamBound` (W32-P43's named premise) is a theorem** for `K` algebraically closed of
characteristic 0, with the sharp bound `n ≤ deg f`. -/
theorem ramBound [IsAlgClosed K] [CharZero K] : W32P43.RamBound K := by
  intro f hmon hdeg hint
  have hP : ∀ i, PN 1 (f.coeff i) := fun i q hq => by
    obtain ⟨k, hk⟩ := hint i q hq
    exact ⟨k, by rw [hk, Nat.cast_one, div_one]⟩
  obtain ⟨z, hz, n, hn1, hnd, hzP⟩ := ramBoundN 1 one_pos f hmon hdeg hP
  refine ⟨z, hz, n, hn1, hnd, fun q hq => ?_⟩
  obtain ⟨k, hk⟩ := hzP q hq
  exact ⟨k, by rw [hk, one_mul]⟩

/-- `EdgeHasRoot` restricted to Puiseux coefficients (`(1/N)ℤ`-supported) -/
def EdgeHasRootP (K : Type*) [Field K] : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : Polynomial (HahnSeries ℚ K), f.Monic → (∀ i, PN N (f.coeff i)) →
    ∀ γ : ℚ, IsSlope (npts (HahnSeries.addVal ℚ K) f) γ →
      ∃ z : HahnSeries ℚ K, z ≠ 0 ∧ f.eval z = 0 ∧ z.order = γ

theorem npts_mem_iff {f : Polynomial (HahnSeries ℚ K)} {x : ℕ × ℚ} :
    x ∈ npts (HahnSeries.addVal ℚ K) f ↔ ∃ i ∈ f.support, x = (i, (f.coeff i).order) := by
  unfold npts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [HahnSeries.addVal_apply_of_ne (mem_support_iff.1 hi), WithTop.untopD_coe]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [HahnSeries.addVal_apply_of_ne (mem_support_iff.1 hi), WithTop.untopD_coe]

/-- **`EdgeHasRoot` for Puiseux coefficients (brief item 3)**: every slope `γ` of the lower Newton
polygon of `f` is the order of a root. -/
theorem edgeHasRootP [IsAlgClosed K] [CharZero K] : EdgeHasRootP K := by
  intro N hN f _ hP γ hs
  obtain ⟨p, hp, r, hr, hne, htie, hmin⟩ := isSlope_iff.1 hs
  obtain ⟨i, hi, rfl⟩ := npts_mem_iff.1 hp
  obtain ⟨j, hj, rfl⟩ := npts_mem_iff.1 hr
  simp only [lin] at htie hmin
  set μ : ℚ := (f.coeff i).order + (i : ℚ) * γ with hμdef
  have hμ : ∀ k q, (f.coeff k).coeff q ≠ 0 → μ ≤ q + k * γ := by
    intro k q hq
    have hk : k ∈ f.support := mem_support_iff.2 (HahnSeries.ne_zero_of_coeff_ne_zero hq)
    have := hmin _ (npts_mem_iff.2 ⟨k, hk, rfl⟩)
    have hord := HahnSeries.order_le_of_coeff_ne_zero hq
    simp only at this
    linarith
  have hEi : (edge f γ μ).coeff i ≠ 0 := by
    rw [edge_coeff, show μ - (i : ℚ) * γ = (f.coeff i).order by rw [hμdef]; ring]
    exact fun h => mem_support_iff.1 hi (HahnSeries.coeff_order_eq_zero.1 h)
  have hEj : (edge f γ μ).coeff j ≠ 0 := by
    rw [edge_coeff, show μ - (j : ℚ) * γ = (f.coeff j).order by linarith]
    exact fun h => mem_support_iff.1 hj (HahnSeries.coeff_order_eq_zero.1 h)
  have hE0 : edge f γ μ ≠ 0 := fun h => hEi (by rw [h, coeff_zero])
  obtain ⟨c, hc0, hcroot⟩ := exists_ne_zero_root hne hEi hEj
  have hs1 : 1 ≤ rootMultiplicity c (edge f γ μ) := (rootMultiplicity_pos hE0).2 hcroot
  obtain ⟨hI3, hlow3, hs03⟩ := newton_step hμ c hE0
  -- denominators: `M = N · den γ`
  set M := N * γ.den with hM
  have hMpos : 0 < M := Nat.mul_pos hN γ.den_pos
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd' : (γ.den : ℚ) ≠ 0 := by exact_mod_cast γ.den_nz
  have hγM : ∃ k : ℤ, γ = k / ((M : ℕ) : ℚ) := ⟨γ.num * N, by
    rw [hM]; push_cast
    conv_lhs => rw [← Rat.num_div_den γ]
    field_simp⟩
  have hμM : ∃ k : ℤ, μ = k / ((M : ℕ) : ℚ) := by
    obtain ⟨k₁, hk₁⟩ := hP i _ (fun h => mem_support_iff.1 hi (HahnSeries.coeff_order_eq_zero.1 h))
    obtain ⟨k₂, hk₂⟩ := hγM
    refine ⟨k₁ * γ.den + i * k₂, ?_⟩
    have hMne : ((M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have e2 := hk₂
    rw [eq_div_iff hMne, hM] at e2
    push_cast at e2
    have e1 : (k₁ : ℚ) / N * (N * γ.den) = k₁ * γ.den := by field_simp
    rw [hμdef, hk₁, eq_div_iff hMne, hM]
    push_cast
    linear_combination e1 + (i : ℚ) * e2
  have hP3 := pn_newtonSub (fun k => (hP k).mono γ.den γ.den_pos) hγM hμM c
  obtain ⟨w, hw, hwpos, -⟩ := root_height _ hs1 M hMpos _ hP3 ⟨hI3, hlow3, hs03⟩
  set z := HahnSeries.single γ (1 : K) * (HahnSeries.C c + w) with hz
  have hzr : f.eval z = 0 := by
    have := newtonSub_eval f γ μ c w
    rw [hw] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)
  have hzγ : z.coeff γ = c := by
    rw [hz, HahnSeries.coeff_single_mul, one_mul, sub_self, HahnSeries.coeff_add,
      HahnSeries.C_apply, HahnSeries.coeff_single_same, hwpos.coeff_zero, add_zero]
  have hz0 : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hzγ]; exact hc0)
  refine ⟨z, hz0, hzr, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hzγ]; exact hc0))
    ((HahnSeries.le_order_iff_forall hz0).2 fun t ht => ?_)⟩
  rw [hz, HahnSeries.coeff_single_mul, one_mul]
  by_contra h
  have := ((Int0.C c).add hwpos.int0) _ h
  linarith

/-- **non-vacuity (G5)**: `y² - x` over `HahnSeries ℚ (AlgebraicClosure ℚ)` satisfies the hypotheses
of `RamBoundN` (N = 1) and has a root with support in `(1/(n))ℤ`, `1 ≤ n ≤ 2`. -/
theorem witness_y2_x :
    ∃ f : Polynomial (HahnSeries ℚ (AlgebraicClosure ℚ)), f.Monic ∧ f.natDegree = 2 ∧
      (∀ i, PN 1 (f.coeff i)) ∧ ∃ z, f.eval z = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 ∧ PN (1 * n) z := by
  set a : HahnSeries ℚ (AlgebraicClosure ℚ) := HahnSeries.single (1 : ℚ) 1
  set f : Polynomial (HahnSeries ℚ (AlgebraicClosure ℚ)) := X ^ 2 - Polynomial.C a
  have hm : f.Monic := monic_X_pow_sub_C a (by norm_num)
  have hd : f.natDegree = 2 := natDegree_X_pow_sub_C
  have hP : ∀ i, PN 1 (f.coeff i) := by
    intro i
    rw [coeff_sub, coeff_X_pow, coeff_C]
    refine PN.sub ?_ ?_
    · split_ifs
      · exact PN.one 1
      · exact PN.zero 1
    · split_ifs
      · exact PN.single' ⟨1, by norm_num⟩ 1
      · exact PN.zero 1
  obtain ⟨z, hz, n, hn1, hn2, hzP⟩ := ramBoundN 1 one_pos f hm (by rw [hd]; norm_num) hP
  exact ⟨f, hm, hd, hP, z, hz, n, hn1, by rw [← hd]; exact hn2, hzP⟩

end W32P43.Own
