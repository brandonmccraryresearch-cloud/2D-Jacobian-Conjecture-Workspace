/-
W31-P43 Phase A, file 2: bounded forms of the unbounded ∃ in the definitions, and the Decidable
instances built from them (each instance is `decidable_of_iff` through a proved equivalence).
FRESH CODE.
-/
import W31P43.Defs

set_option autoImplicit false

namespace W31P43

theorem mem_irange {lo hi x : ℤ} : x ∈ irange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold irange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h0 : (0 : ℤ) ≤ hi - lo + 1 := by
      by_contra hc
      push Not at hc
      rw [Int.toNat_of_nonpos hc.le] at hk
      omega
    have : ((hi - lo + 1).toNat : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg h0
    have hk' : (k : ℤ) < hi - lo + 1 := by rw [← this]; exact_mod_cast hk
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(x - lo).toNat, ?_, ?_⟩
    · have a1 : ((x - lo).toNat : ℤ) = x - lo := Int.toNat_of_nonneg (by omega)
      have a2 : ((hi - lo + 1).toNat : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
      have : ((x - lo).toNat : ℤ) < ((hi - lo + 1).toNat : ℤ) := by rw [a1, a2]; omega
      exact_mod_cast this
    · have a1 : ((x - lo).toNat : ℤ) = x - lo := Int.toNat_of_nonneg (by omega)
      rw [a1]; omega

namespace Ed

instance (e : Ed) (μ : ℤ) : Decidable (e.Mu3 μ) := by unfold Mu3; infer_instance

theorem mu3_bound {e : Ed} {μ : ℤ} (h : e.Mu3 μ) : μ ∈ irange 1 (muMax e) := by
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := h
  have hbb : 0 < e.bb := by
    by_contra hc
    push Not at hc
    have : μ * e.bb ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hc
    omega
  rw [mem_irange]
  refine ⟨h1, ?_⟩
  unfold muMax
  exact Int.le_ediv_of_mul_le hbb h2

instance decExMu3 (e : Ed) : Decidable (∃ μ, e.Mu3 μ) :=
  decidable_of_iff (∃ μ ∈ irange 1 (muMax e), e.Mu3 μ)
    ⟨fun ⟨μ, _, h⟩ => ⟨μ, h⟩, fun ⟨μ, h⟩ => ⟨μ, mu3_bound h, h⟩⟩

instance (PL : ℤ → ℤ → Prop) [DecidableRel PL] (e : Ed) : Decidable (e.Valid PL) := by
  unfold Valid; infer_instance

instance (PL : ℤ → ℤ → Prop) [DecidableRel PL] (e : Ed) (μ : ℤ) : Decidable (e.ValidM PL μ) := by
  unfold ValidM; infer_instance

theorem validM_of {PL : ℤ → ℤ → Prop} {e : Ed} (hv : e.Valid PL) {μ : ℤ} (hμ : e.Mu3 μ) :
    e.ValidM PL μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12⟩ := hv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hμ, h12⟩

instance decSimple (e : Ed) : Decidable e.Simple :=
  decidable_of_iff (∃ μ ∈ irange 1 (muMax e), e.Mu3 μ ∧ μ * e.bb - 1 = e.gap ∧ (e.gap > 1 ∨ e.b' > 0))
    ⟨fun ⟨μ, _, h⟩ => ⟨μ, h⟩, fun ⟨μ, h⟩ => ⟨μ, mu3_bound h.1, h⟩⟩

instance (e : Ed) (γ : ℤ) : Decidable (e.InGamma γ) := by unfold InGamma; infer_instance
instance (e : Ed) (γ : ℤ) : Decidable (e.AdmG γ) := by unfold AdmG; infer_instance

theorem gen_iff (e : Ed) (A1 : Cn) :
    e.Gen A1 ↔ 1 ≤ A1.a ∧ 1 ≤ A1.b ∧
      ((A1 = ⟨e.a', e.l, e.b'⟩ ∧ e.a' < e.l * e.b') ∨
       (e.a' > e.l * e.b' ∧ e.InGamma A1.b ∧ e.AdmG A1.b ∧ A1 = ⟨e.aγ A1.b, e.l1, A1.b⟩)) := by
  unfold Gen
  constructor
  · rintro ⟨h1, h2, h | ⟨h3, γ, h4, h5, rfl⟩⟩
    · exact ⟨h1, h2, Or.inl h⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, h4, h5, rfl⟩⟩
  · rintro ⟨h1, h2, h | ⟨h3, h4, h5, h6⟩⟩
    · exact ⟨h1, h2, Or.inl h⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, A1.b, h4, h5, h6⟩⟩

instance decGen (e : Ed) (A1 : Cn) : Decidable (e.Gen A1) :=
  decidable_of_iff _ (gen_iff e A1).symm

end Ed

instance (PL : ℤ → ℤ → Prop) [DecidableRel PL] (e e1 : Ed) : Decidable (Child PL e e1) := by
  unfold Child; infer_instance

end W31P43
