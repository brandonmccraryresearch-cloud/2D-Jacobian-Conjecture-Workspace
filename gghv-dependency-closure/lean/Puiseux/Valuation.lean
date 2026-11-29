/- ==================== A2 — Puiseux valuation (Phase 1) ====================
   CLAIM: `PuiseuxSeries.val : AddValuation (PuiseuxSeries K) (WithTop ℚ)` is
     the restriction of Mathlib `HahnSeries.addVal` to the Puiseux subfield,
     with the API surface Layer B needs (`val_apply`, `val_eq_order`,
     `val_div`, `val_C`, `val_toHahn_one`).
   STATUS: NEW (Phase 1). The `val` definition and the `val_apply` `rfl`
     were probe-verified in Phase 0 (probe 2, exit 0); the API lemmas are
     proved here and audited with `#print axioms` (permitted triple only).
   Grades (HLRE v5.1, Track F): the theorems below grade F1 once the
     in-tree compile + axioms audit pass; nothing here closes a gap on
     its own. `link_84` stays CONDITIONAL (on B0).
   Naming: the valuation is `PuiseuxSeries.val` (Cureton namespace);
   the A3 design doc's `Puiseux.val` is shorthand for this name.
   Sign convention (a3_design §3, confirmed against the REPAIRED
   interface in Phase 1): `degQ := -val`, i.e. `degQ = deg_x`. The
   repair (`PiRoot.hlam : 0 ≤ lam`) keeps `lam = 1/7 > 0` on major
   fibres, so the forced-sign argument still holds via `hdeg` + the
   F9 major instance values.
   -/
module

public import Puiseux.Basic
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

namespace PuiseuxSeries

variable {K : Type*} [Field K]

/-- The additive valuation on Puiseux series: `HahnSeries.addVal ℚ K`
    (least support index, `⊤` at 0) restricted to the Puiseux subfield
    along the subtype coercion. `LaurentSeries K` needs no transport:
    it is (reducibly) `HahnSeries ℤ K` (`abbrev`, LaurentSeries.lean:102).
    The `x.1`/`x.val` spelling is mandatory — the `PuiseuxSeries K`
    ascription does not unfold to the subtype coercion (probe 1). -/
noncomputable def val : AddValuation (PuiseuxSeries K) (WithTop ℚ) :=
  (HahnSeries.addVal ℚ K).comap (PuiseuxSeries.subfield K).subtype

/-- `val` unfolds to `addVal` on the underlying Hahn series. -/
theorem val_apply (x : PuiseuxSeries K) :
    val (K := K) x = HahnSeries.addVal ℚ K x.1 := rfl

/-- `val` of `0` is `⊤`. -/
theorem val_zero : val (K := K) (0 : PuiseuxSeries K) = ⊤ := by
  show HahnSeries.addVal ℚ K (0 : HahnSeries ℚ K) = ⊤
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_zero]

/-- `val x = ⊤` iff `x = 0`. -/
theorem val_eq_top_iff {x : PuiseuxSeries K} :
    val (K := K) x = ⊤ ↔ x = 0 :=
  AddValuation.top_iff _

/-- For `x ≠ 0`, `val x` is the least support index (`order`) of the
    underlying Hahn series, cast to `ℚ`. This is the form B6 uses for
    `degQ α := -((evalQ α).1.order : ℚ)` (a3_design §3.2). -/
theorem val_eq_order {x : PuiseuxSeries K} (hx : x ≠ 0) :
    val (K := K) x = ((x.1.order : ℚ) : WithTop ℚ) := by
  rw [val_apply]
  exact HahnSeries.addVal_apply_of_ne (fun h => hx (Subtype.ext h))

/-- `val` is multiplicative on division (the `AddValuation.map_div` rule). -/
theorem val_div (x y : PuiseuxSeries K) :
    val (K := K) (x / y) = val (K := K) x - val (K := K) y :=
  AddValuation.map_div _

/-- `val` of a nonzero constant is `0`: the constant series `C a` has
    order `0` (`HahnSeries.order_C`), and `toHahn K 1` fixes it
    (`toHahn_single` at `k = 0`). Stated via the `LaurentSeries K`
    image to avoid depending on an `Algebra K (PuiseuxSeries K)`
    instance, which Cureton does not provide. -/
theorem val_C {a : K} (ha : a ≠ 0) :
    val (K := K) (algebraMap (LaurentSeries K) (PuiseuxSeries K) (HahnSeries.C a)) = 0 := by
  have hC : LaurentSeries.toHahn K 1 (HahnSeries.C a) = HahnSeries.C a := by
    rw [HahnSeries.C_apply, LaurentSeries.toHahn_single]
    simp
  have hne : LaurentSeries.toHahn K 1 (HahnSeries.C a) ≠ 0 := by
    rw [hC]
    exact HahnSeries.C_ne_zero ha
  rw [val_apply]
  show HahnSeries.addVal ℚ K (LaurentSeries.toHahn K 1 (HahnSeries.C a)) = 0
  rw [HahnSeries.addVal_apply_of_ne hne, hC, HahnSeries.order_C]
  simp

/-- L-toHahn: `addVal` is preserved by `toHahn K 1` (order-preserving on
    the nose — `orderTop_embDomain` with the exponent map `k ↦ (k : ℚ)`).
    The `toHahn`-to-`embDomain` unfolding flagged ABSTAIN in the design
    is discharged here by a `calc` step: `orderTop_embDomain` unifies
    by defeq at default transparency, where `rw` failed (the unfolded
    `toHahn` proof terms are not type-correct at `rw`'s implicit
    transparency — the `Function.Injective` vs `∀`-statement mismatch). -/
theorem addVal_toHahn_one {f : LaurentSeries K} (hf : f ≠ 0) :
    HahnSeries.addVal ℚ K (LaurentSeries.toHahn K 1 f) = ((f.order : ℚ) : WithTop ℚ) := by
  have hinj : Function.Injective (LaurentSeries.toHahn K 1) :=
    HahnSeries.embDomain_injective
  have hf1 : LaurentSeries.toHahn K 1 f ≠ 0 :=
    fun h => hf (hinj (h.trans (map_zero _).symm))
  rw [HahnSeries.addVal_apply_of_ne hf1, HahnSeries.order_eq_orderTop_of_ne_zero hf1]
  calc (LaurentSeries.toHahn K 1 f).orderTop
      = WithTop.map (fun k : ℤ => (k : ℚ) / ((1 : ℕ+) : ℕ)) f.orderTop :=
        HahnSeries.orderTop_embDomain
    _ = ((f.order : ℚ) : WithTop ℚ) := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.map_coe]
        congr 1
        simp

/-- `val` of a Laurent series viewed in Puiseux series is its integer
    order, cast to `ℚ`. -/
theorem val_toHahn_one {f : LaurentSeries K} (hf : f ≠ 0) :
    val (K := K) (algebraMap (LaurentSeries K) (PuiseuxSeries K) f)
      = ((f.order : ℚ) : WithTop ℚ) := by
  rw [val_apply]
  show HahnSeries.addVal ℚ K (LaurentSeries.toHahn K 1 f) = ((f.order : ℚ) : WithTop ℚ)
  exact addVal_toHahn_one hf

end PuiseuxSeries
