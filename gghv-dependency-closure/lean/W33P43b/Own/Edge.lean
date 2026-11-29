/-
W33-P43b — brief item 3 (optional): the precise blocker for the general-Hahn
`W32P43.EdgeHasRoot`.  We isolate ONE Prop, `HeightRoot K` (a polynomial over Hahn series with
integral coefficients whose reduction has `Y`-order exactly `r ≥ 1` has a root of positive order —
the Hensel/Kaplansky step for ARBITRARY well-founded rational supports), and prove in the kernel
`HeightRoot K → W32P43.EdgeHasRoot K` (K algebraically closed).  The bounded-denominator case of
`HeightRoot` is the OWN W32 theorem `root_height` (`heightRootP`).  `HeightRoot K` itself is NOT
proved here (it is the algebraic-closedness content of the full Hahn field).
FRESH CODE: written from scratch; no Cureton code; does not import the vendored tree.
-/
import W32P43b.Own.Final

set_option autoImplicit false

namespace W33P43b.Own

open Polynomial W32P43.Own W32P43.Newton

variable {K : Type*} [Field K]

/-- **HeightRoot** (the general-support Hensel/Kaplansky step; NOT proved here). -/
def HeightRoot (K : Type*) [Field K] : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : Polynomial (HahnSeries ℚ K), Height r f →
    ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ Pos w

/-- the bounded-denominator case of `HeightRoot` holds (OWN W32 `root_height`) -/
theorem heightRootP [IsAlgClosed K] [CharZero K] (r : ℕ) (hr : 1 ≤ r) (N : ℕ) (hN : 0 < N)
    (f : Polynomial (HahnSeries ℚ K)) (hP : ∀ i, PN N (f.coeff i)) (hH : Height r f) :
    ∃ w : HahnSeries ℚ K, f.eval w = 0 ∧ Pos w := by
  obtain ⟨w, hw, hpos, -⟩ := root_height r hr N hN f hP hH
  exact ⟨w, hw, hpos⟩

/-- **Reduction (item 3)**: `HeightRoot K` implies the general-Hahn `W32P43.EdgeHasRoot K`. -/
theorem edgeHasRoot_of_heightRoot [IsAlgClosed K] (h : HeightRoot K) : W32P43.EdgeHasRoot K := by
  intro f _ γ hs
  obtain ⟨p, hp, r, hr, hne, htie, hmin⟩ := isSlope_iff.1 hs
  obtain ⟨i, hi, rfl⟩ := npts_mem_iff.1 hp
  obtain ⟨j, hj, rfl⟩ := npts_mem_iff.1 hr
  simp only [lin] at htie hmin
  set μ : ℚ := (f.coeff i).order + (i : ℚ) * γ with hμdef
  have hμ : ∀ k q, (f.coeff k).coeff q ≠ 0 → μ ≤ q + k * γ := by
    intro k q hq
    have hk : k ∈ f.support := mem_support_iff.2 (HahnSeries.ne_zero_of_coeff_ne_zero hq)
    have h1 := hmin _ (npts_mem_iff.2 ⟨k, hk, rfl⟩)
    have hord := HahnSeries.order_le_of_coeff_ne_zero hq
    simp only at h1
    linarith
  have hEi : (edge f γ μ).coeff i ≠ 0 := by
    rw [edge_coeff, show μ - (i : ℚ) * γ = (f.coeff i).order by rw [hμdef]; ring]
    exact fun h0 => mem_support_iff.1 hi (HahnSeries.coeff_order_eq_zero.1 h0)
  have hEj : (edge f γ μ).coeff j ≠ 0 := by
    rw [edge_coeff, show μ - (j : ℚ) * γ = (f.coeff j).order by linarith]
    exact fun h0 => mem_support_iff.1 hj (HahnSeries.coeff_order_eq_zero.1 h0)
  have hE0 : edge f γ μ ≠ 0 := fun h0 => hEi (by rw [h0, coeff_zero])
  obtain ⟨c, hc0, hcroot⟩ := exists_ne_zero_root hne hEi hEj
  have hs1 : 1 ≤ rootMultiplicity c (edge f γ μ) := (rootMultiplicity_pos hE0).2 hcroot
  obtain ⟨hI3, hlow3, hs03⟩ := newton_step hμ c hE0
  obtain ⟨w, hw, hwpos⟩ := h _ hs1 _ ⟨hI3, hlow3, hs03⟩
  set z := HahnSeries.single γ (1 : K) * (HahnSeries.C c + w) with hz
  have hzr : f.eval z = 0 := by
    have h2 := newtonSub_eval f γ μ c w
    rw [hw] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)
  have hzγ : z.coeff γ = c := by
    rw [hz, HahnSeries.coeff_single_mul, one_mul, sub_self, HahnSeries.coeff_add,
      HahnSeries.C_apply, HahnSeries.coeff_single_same, hwpos.coeff_zero, add_zero]
  have hz0 : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hzγ]; exact hc0)
  refine ⟨z, hz0, hzr, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hzγ]; exact hc0))
    ((HahnSeries.le_order_iff_forall hz0).2 fun t ht => ?_)⟩
  rw [hz, HahnSeries.coeff_single_mul, one_mul]
  by_contra h3
  have h4 := ((Int0.C c).add hwpos.int0) _ h3
  linarith

end W33P43b.Own
