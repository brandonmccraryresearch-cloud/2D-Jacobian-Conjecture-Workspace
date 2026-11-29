/-
W33-P43b — AGREEMENT module.  The ONLY W33 module that imports the vendored Cureton tree
(`Puiseux`, Apache-2.0; attribution: Dean Cureton's Puiseux formalization, vendored unchanged in
gghv-dependency-closure/lean/Puiseux/, LICENSE there).  No Cureton code is copied here.
Purpose: show that the OWN definitions/statements of `W33P43b.Own` coincide with Cureton's:
* `agree_toHahn`   : OWN `lhomP K n` = Cureton `LaurentSeries.toHahn K n`;
* `agree_subfield` : OWN `PSub K` = Cureton `PuiseuxSeries.subfield K` — proved from Cureton's
  DEFINITIONS only (no Cureton lemma is used);
* the statement of Cureton's `mem_subfield_iff_support`, root existence and `IsAlgClosed`
  re-proved from the OWN development; statement identity with Cureton's theorems checked by `rfl`
  between the two proofs (proof irrelevance: it typechecks iff the two Props are definitionally equal).
-/
import W33P43b.Own.Puis
import Puiseux

set_option autoImplicit false

namespace W33P43b.Agree

open Polynomial W33P43b.Own

variable {K : Type*} [Field K]

/-- **AGREEMENT (embedding)**: the OWN embedding equals Cureton's `toHahn` at every index. -/
theorem agree_toHahn (n : ℕ+) : lhomP K n = LaurentSeries.toHahn K n := by
  refine RingHom.ext fun a => ?_
  show HahnSeries.embDomain _ a = HahnSeries.embDomain _ a
  congr 1

/-- **AGREEMENT (subfield)**: the OWN Puiseux subfield equals Cureton's.  Uses only Cureton's
definitions `PuiseuxSeries.subfield` (a supremum of field ranges) and `LaurentSeries.toHahn`. -/
theorem agree_subfield : PSub K = PuiseuxSeries.subfield K := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n, a, rfl⟩ := mem_PSub_iff_range.1 hx
    have h : lhomP K n a ∈ (LaurentSeries.toHahn K n).fieldRange := by
      rw [agree_toHahn]; exact RingHom.mem_fieldRange_self _ a
    exact (le_iSup (fun m : ℕ+ => (LaurentSeries.toHahn K m).fieldRange) n) h
  · show (⨆ n : ℕ+, (LaurentSeries.toHahn K n).fieldRange) ≤ PSub K
    refine iSup_le fun n => ?_
    intro y hy
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hy
    rw [← agree_toHahn]
    exact lhomP_mem n a

/-- **AGREEMENT (type)**: OWN Puiseux type ≃+* Cureton's, commuting with the inclusions. -/
noncomputable def agreeEquiv : OwnPuiseux K ≃+* PuiseuxSeries K :=
  RingEquiv.subfieldCongr agree_subfield

theorem agreeEquiv_val (y : OwnPuiseux K) :
    (PuiseuxSeries.subfield K).subtype (agreeEquiv y) = (PSub K).subtype y := rfl

theorem agree_type : OwnPuiseux K = PuiseuxSeries K := by
  show ↥(PSub K) = ↥(PuiseuxSeries.subfield K)
  rw [agree_subfield]

/-- **AGREEMENT (algebra map)**: Cureton's `K((t))`-algebra map on `PuiseuxSeries K` is the OWN
index-1 embedding. -/
theorem agree_algebraMap (a : LaurentSeries K) :
    (PuiseuxSeries.subfield K).subtype (algebraMap (LaurentSeries K) (PuiseuxSeries K) a) =
      lhomP K 1 a := by
  rw [agree_toHahn]; rfl

/-- **OWN proof of the statement of Cureton's `PuiseuxSeries.mem_subfield_iff_support`**
(the last Cureton lemma used in W32's `Agree.lean`), from `agree_subfield` + the OWN lemma. -/
theorem mem_subfield_iff_support_own {x : HahnSeries ℚ K} :
    x ∈ PuiseuxSeries.subfield K ↔ ∃ n : ℕ+, ∀ q ∈ x.support, ∃ k : ℤ, q = (k : ℚ) / (n : ℚ) := by
  rw [← agree_subfield]; exact mem_PSub_iff_support

/-- statement identity with Cureton's lemma (typechecks iff the two Props are defeq) -/
theorem same_stmt_mem_subfield_iff_support (x : HahnSeries ℚ K) :
    (mem_subfield_iff_support_own (x := x)) = (PuiseuxSeries.mem_subfield_iff_support K (x := x)) :=
  rfl

/-- Prop-level agreement of the support characterizations (OWN subfield vs Cureton subfield). -/
theorem agree_mem_support_prop :
    (∀ x : HahnSeries ℚ K, x ∈ PSub K ↔ ∃ n : ℕ+, ∀ q ∈ x.support, ∃ k : ℤ, q = (k : ℚ) / (n : ℚ)) ↔
    (∀ x : HahnSeries ℚ K, x ∈ PuiseuxSeries.subfield K ↔
      ∃ n : ℕ+, ∀ q ∈ x.support, ∃ k : ℤ, q = (k : ℚ) / (n : ℚ)) := by
  rw [agree_subfield]

/-- **Prop-level agreement of root existence**: the OWN statement (OWN embedding, OWN subfield)
is equivalent to Cureton's statement. -/
theorem agree_root_prop :
    (∀ (n : ℕ+) {p : Polynomial (LaurentSeries K)}, p.Monic → 1 ≤ p.natDegree →
      ∃ x ∈ PSub K, (p.map (lhomP K n)).eval x = 0) ↔
    (∀ (n : ℕ+) {p : Polynomial (LaurentSeries K)}, p.Monic → 1 ≤ p.natDegree →
      ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0) := by
  simp only [agree_subfield, agree_toHahn]

/-- **OWN proof of Cureton's `PuiseuxSeries.exists_root_mem_subfield` statement** (no Cureton
theorem used; only the agreement of definitions). -/
theorem exists_root_mem_subfield_own [IsAlgClosed K] [CharZero K] (n : ℕ+)
    {p : Polynomial (LaurentSeries K)} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0 :=
  agree_root_prop.1 (fun n _ hp hdeg => own_exists_root_mem_subfield n hp hdeg) n hp hdeg

theorem same_stmt_exists_root [IsAlgClosed K] [CharZero K] :
    (@exists_root_mem_subfield_own K _ _ _) = (@PuiseuxSeries.exists_root_mem_subfield K _ _ _) :=
  rfl

/-- **AGREEMENT (algebraic closedness, Prop level)**. -/
theorem agree_isAlgClosed_iff : IsAlgClosed (OwnPuiseux K) ↔ IsAlgClosed (PuiseuxSeries K) :=
  ⟨fun _ => IsAlgClosed.of_ringEquiv (OwnPuiseux K) (PuiseuxSeries K) agreeEquiv,
   fun _ => IsAlgClosed.of_ringEquiv (PuiseuxSeries K) (OwnPuiseux K) agreeEquiv.symm⟩

/-- **OWN proof of Cureton's `IsAlgClosed (PuiseuxSeries K)`** (no Cureton theorem used). -/
theorem isAlgClosed_puiseux_own [IsAlgClosed K] [CharZero K] : IsAlgClosed (PuiseuxSeries K) :=
  agree_isAlgClosed_iff.1 isAlgClosed_ownPuiseux

theorem same_stmt_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    (@isAlgClosed_puiseux_own K _ _ _) = (PuiseuxSeries.isAlgClosed K) := rfl

/-- Cross-check in the other direction: Cureton's theorems give the OWN statements (REUSE → OWN). -/
theorem own_root_from_cureton [IsAlgClosed K] [CharZero K] (n : ℕ+)
    {p : Polynomial (LaurentSeries K)} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x ∈ PSub K, (p.map (lhomP K n)).eval x = 0 :=
  agree_root_prop.2 (fun n _ hp hdeg => PuiseuxSeries.exists_root_mem_subfield n hp hdeg) n hp hdeg

/-- the false agreement planted as PF is refuted in the kernel -/
theorem false_agreement_refuted : lhom K 2 (by norm_num) ≠ LaurentSeries.toHahn K 1 := by
  intro h
  apply lhom_two_ne_one (K := K)
  rw [h, ← agree_toHahn]
  rfl

end W33P43b.Agree
