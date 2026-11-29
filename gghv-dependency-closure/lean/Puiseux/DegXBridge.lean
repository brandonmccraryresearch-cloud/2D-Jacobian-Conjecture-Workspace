/- ==================== A3 — deg_x compatibility bridge (Phase 1) ====================
   CLAIM: the `RatFunc K → LaurentSeries K` embedding sending `X ↦ t⁻¹`
     (expansion at infinity, `t := x⁻¹`), built from a polynomial map
     plus `RatFunc.liftRingHom`, satisfies the compatibility lemma
     `PuiseuxSeries.val (embPuiseux r) = ↑(-r.intDegree)` — the
     additive equation `addVal = -intDegree`. The sign convention
     `degQ := -val` is FORCED (a3_design §3), and is confirmed here
     against the REPAIRED `Thm73Data` interface (`PiRoot.hlam : 0 ≤ lam`;
     major fibres keep `lam = 1/7 > 0` via `hdeg`).
   STATUS: NEW (Phase 1). The defs (`polyMapAtInfty`, `embAtInfty`,
     `embPuiseux`) and the `X`-computation were probe-verified in
     Phase 0 (probe 2, exit 0); the proofs below are proved here and
     audited with `#print axioms` (permitted triple only).
   What is NOT used: the Mathlib at-0 coercion `RatFunc → LaurentSeries`
     (expansion at 0, `X ↦ t` — wrong direction); no `t ↦ t⁻¹`
     endomorphism of `LaurentSeries K` exists. No valuation-extension /
     Chevalley machinery (`Valuation.HasExtension` is hypothesis-only
     and is never invoked). The value-type conversion is carried
     explicitly as the additive equation, not as an order-isomorphism
     between value groups (a3_design §2.4).
   Grades (HLRE v5.1, Track F): the theorems below grade F1 once the
     in-tree compile + axioms audit pass. `link_84` stays CONDITIONAL
     (on B0).
   -/
module

public import Puiseux.Basic
public import Puiseux.Valuation
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

open Polynomial HahnSeries

variable {K : Type*} [Field K]

/-- The polynomial map `K[X] →+* LaurentSeries K` sending `X ↦ t⁻¹`
    (`t = single 1 1`, so `x := t⁻¹ = single (-1) 1`). A plain
    `RingHom`, deliberately NOT an `algebraMap` — there is already an
    `Algebra (RatFunc K) (LaurentSeries K)` instance (the at-0 one);
    a second algebra structure would be a diamond. -/
noncomputable def polyMapAtInfty : K[X] →+* LaurentSeries K :=
  (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K) : LaurentSeries K)).toRingHom

/-- `polyMapAtInfty` sends `X` to `single (-1) 1`. -/
theorem polyMapAtInfty_X :
    polyMapAtInfty (K := K) Polynomial.X
      = HahnSeries.single (-1 : ℤ) (1 : K) := by
  simp [polyMapAtInfty]

/-- Coefficient formula for the polynomial map: the coefficient at `g`
    is the sum over `j ≤ natDegree p` of `p.coeff j` when `g = -j`,
    else `0`. This is the computation behind both nonzero-preservation
    and the value computation (L-poly). -/
theorem polyMapAtInfty_coeff (p : K[X]) (g : ℤ) :
    (polyMapAtInfty (K := K) p).coeff g
      = ∑ j ∈ Finset.range (p.natDegree + 1),
          if g = -(j : ℤ) then p.coeff j else 0 := by
  show ((Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K) : LaurentSeries K)) p).coeff g
      = ∑ j ∈ Finset.range (p.natDegree + 1),
          if g = -(j : ℤ) then p.coeff j else 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LaurentSeries.algebraMap_apply, HahnSeries.single_pow]
  simp only [HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.coeff_single, one_pow, mul_one, zero_add]
  have hsmul : j • (-1 : ℤ) = -(j : ℤ) := by simp
  rw [hsmul]
  by_cases h : g = -↑j <;> simp [h]

/-- The one real lemma of A3: `polyMapAtInfty` preserves nonzeroness.
    Proof (direct coefficient computation, the design's fallback route):
    the coefficient at `-(natDegree p)` is `p.leadingCoeff ≠ 0`. -/
theorem polyMapAtInfty_ne_zero {p : K[X]} (hp : p ≠ 0) :
    polyMapAtInfty (K := K) p ≠ 0 := by
  intro h0
  have hsum : (∑ j ∈ Finset.range (p.natDegree + 1),
        if (-(p.natDegree : ℤ)) = -(j : ℤ) then p.coeff j else 0)
      = p.leadingCoeff := by
    rw [Finset.sum_eq_single p.natDegree]
    · rw [ite_eq_left rfl, Polynomial.coeff_natDegree]
    · intro j _ hj
      rw [ite_eq_right]
      intro h
      exact hj (by exact_mod_cast (neg_inj.mp h).symm)
    · simp
  have hcoeff := polyMapAtInfty_coeff p (-(p.natDegree : ℤ))
  rw [hsum] at hcoeff
  rw [h0, HahnSeries.coeff_zero] at hcoeff
  exact (Polynomial.leadingCoeff_ne_zero.mpr hp) hcoeff.symm

/-- L-poly, order form: the least support index of `polyMapAtInfty p`
    is `-natDegree p`. Via `orderTop_eq_of_le`: the coefficient at
    `-natDegree p` is the nonzero leading coefficient, and every
    support index is `≥ -natDegree p` (a nonzero coefficient at `g`
    forces `g = -j` for some `j ≤ natDegree p`). -/
theorem polyMapAtInfty_order {p : K[X]} (hp : p ≠ 0) :
    (polyMapAtInfty (K := K) p).order = -(p.natDegree : ℤ) := by
  have hne : polyMapAtInfty (K := K) p ≠ 0 := polyMapAtInfty_ne_zero hp
  rw [← WithTop.coe_eq_coe, HahnSeries.order_eq_orderTop_of_ne_zero hne]
  apply HahnSeries.orderTop_eq_of_le
  · rw [HahnSeries.mem_support, polyMapAtInfty_coeff]
    have hsum : (∑ j ∈ Finset.range (p.natDegree + 1),
          if (-(p.natDegree : ℤ)) = -(j : ℤ) then p.coeff j else 0)
        = p.leadingCoeff := by
      rw [Finset.sum_eq_single p.natDegree]
      · rw [ite_eq_left rfl, Polynomial.coeff_natDegree]
      · intro j _ hj
        rw [ite_eq_right]
        intro h
        exact hj (by exact_mod_cast (neg_inj.mp h).symm)
      · simp
    rw [hsum]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · intro g' hg'
    rw [HahnSeries.mem_support, polyMapAtInfty_coeff] at hg'
    by_contra hlt
    push Not at hlt
    apply hg'
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    intro h
    have hjN : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hge : (-(p.natDegree : ℤ)) ≤ (-(j : ℤ)) := by
      apply neg_le_neg
      exact_mod_cast hjN
    rw [← h] at hge
    exact (not_le_of_gt hlt) hge

/-- L-poly, value form: `addVal` of the polynomial map is `-natDegree`. -/
theorem addVal_polyMapAtInfty {p : K[X]} (hp : p ≠ 0) :
    HahnSeries.addVal ℤ K (polyMapAtInfty (K := K) p)
      = ((-p.natDegree : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.addVal_apply_of_ne (polyMapAtInfty_ne_zero hp),
    polyMapAtInfty_order hp]

/-- `polyMapAtInfty` sends nonzero polynomials to non-zero-divisors
    (in a field, nonzero = unit). -/
theorem polyMapAtInfty_mem_nonZeroDivisors {p : K[X]} (hp : p ≠ 0) :
    polyMapAtInfty (K := K) p ∈ nonZeroDivisors (LaurentSeries K) :=
  mem_nonZeroDivisors_iff_ne_zero.mpr (polyMapAtInfty_ne_zero hp)

/-- The lift hypothesis for `RatFunc.liftRingHom`: nonzero polynomials
    map to non-zero-divisors (in a field, nonzero = unit). -/
theorem polyMapAtInfty_nonZeroDivisors_le :
    nonZeroDivisors K[X] ≤
      Submonoid.comap (polyMapAtInfty (K := K))
        (nonZeroDivisors (LaurentSeries K)) := by
  intro p hp
  exact polyMapAtInfty_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mp hp)

/-- The embedding `RatFunc K →+* LaurentSeries K` (expansion at
    infinity): the polynomial map lifted to the fraction field. -/
noncomputable def embAtInfty : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom (polyMapAtInfty (K := K))
    polyMapAtInfty_nonZeroDivisors_le

/-- The composite into Puiseux series (via Cureton's algebra instance,
    `toHahn K 1` corestricted to the subfield). -/
noncomputable def embPuiseux : RatFunc K →+* PuiseuxSeries K :=
  (algebraMap (LaurentSeries K) (PuiseuxSeries K)).comp (embAtInfty (K := K))

/-- `embAtInfty` agrees with `polyMapAtInfty` on polynomials. -/
theorem embAtInfty_algebraMap (p : K[X]) :
    embAtInfty (K := K) (algebraMap K[X] (RatFunc K) p)
      = polyMapAtInfty (K := K) p := by
  have h1 : algebraMap K[X] (RatFunc K) p
      = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) 1 := by
    simp
  unfold embAtInfty
  rw [h1, RatFunc.liftRingHom_apply_div]
  simp

/-- `embPuiseux` agrees with `polyMapAtInfty` (via the LaurentSeries
    algebra map) on polynomials. -/
theorem embPuiseux_algebraMap (p : K[X]) :
    embPuiseux (K := K) (algebraMap K[X] (RatFunc K) p)
      = algebraMap (LaurentSeries K) (PuiseuxSeries K)
          (polyMapAtInfty (K := K) p) := by
  unfold embPuiseux
  rw [RingHom.comp_apply, embAtInfty_algebraMap]

/-- Main compatibility lemma (additive form): `Puiseux.val` of the
    embedded rational function is `-intDegree`. Proof: write
    `r = num / denom`, use `val_div` + the L-poly value on each side.
    Numerical check: `r = X` gives `val = -1 = -intDegree X` ✓;
    `r = 1/X` gives `val = 1` ✓; `r = C k` gives `val = 0` ✓. -/
theorem val_embAtInfty {r : RatFunc K} (hr : r ≠ 0) :
    PuiseuxSeries.val (embPuiseux (K := K) r)
      = ((-r.intDegree : ℚ) : WithTop ℚ) := by
  have hrnum : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hrden : r.denom ≠ 0 := r.denom_ne_zero
  have key : ((-r.num.natDegree : ℤ) : ℚ) - ((-r.denom.natDegree : ℤ) : ℚ)
      = -(r.intDegree : ℚ) := by
    rw [RatFunc.intDegree]
    push_cast
    ring
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, PuiseuxSeries.val_div, embPuiseux_algebraMap,
    embPuiseux_algebraMap,
    PuiseuxSeries.val_toHahn_one (polyMapAtInfty_ne_zero hrnum),
    PuiseuxSeries.val_toHahn_one (polyMapAtInfty_ne_zero hrden),
    polyMapAtInfty_order hrnum, polyMapAtInfty_order hrden,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub, key]

/-- Zero case: `val` of the embedded `0` is `⊤`. -/
theorem val_embAtInfty_zero :
    PuiseuxSeries.val (embPuiseux (K := K) (0 : RatFunc K)) = ⊤ := by
  rw [map_zero]
  exact PuiseuxSeries.val_zero

/-- Evaluation of `P ∈ K[X][Y]` at `(x, α)` with `x := t⁻¹` (the
    coefficient map is `polyMapAtInfty` lifted to Puiseux series).
    Consumed by B1: `evalQ α := evalXY Q α`, `evalP α := evalXY P α`,
    and a Puiseux root of `P` is an `α` with `evalP α = 0`. -/
noncomputable def evalXY (P : Polynomial (K[X])) (α : PuiseuxSeries K) : PuiseuxSeries K :=
  Polynomial.eval₂
    ((algebraMap (LaurentSeries K) (PuiseuxSeries K)).comp
      (polyMapAtInfty (K := K)))
    α P
