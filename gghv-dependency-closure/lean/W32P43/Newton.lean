/-
W32-P43 Phase B, B1 — a standalone Newton polygon / slopes API.  FRESH CODE (own namespace
`W32P43.Newton`; no Cureton code copied or imported).

* `face pts γ`        : the points of a finite set `pts ⊆ ℕ × ℚ` minimising `q + i·γ`
                         (the face of the lower convex hull cut out by the line of slope `-γ`);
* `IsSlope pts γ`     : that face has ≥ 2 points, i.e. `-γ` is the slope of an edge of the lower hull;
* `cands pts`, `slopes pts` : the finite (computable) set of all such `γ`, with `mem_slopes`;
* `edgePoly`          : the edge polynomial of `f ∈ K⟦x⟧[y]` at `γ` (sum over the face of the
                         leading coefficients);
* `root_two_min`      : over ANY field `L` with an additive valuation `v`, a nonzero root `z` of
                         `f ≠ 0` makes the minimum of `v(a_i) + i·v(z)` attained at two distinct
                         indices of the support;
* `root_isSlope`      : the same for `v` with values in `WithTop ℚ`: `v(z)` is minus a slope of the
                         lower Newton polygon of `{(i, v(a_i))}` (`IsSlope … (v z)`).
* `hahn_root_isSlope` : instance for `HahnSeries ℚ K` (the field where Puiseux roots live) with its
                         order valuation `HahnSeries.addVal`.
-/
import Mathlib

set_option autoImplicit false

namespace W32P43.Newton

open Polynomial

/-! ### combinatorics of the lower hull of a finite point set in `ℕ × ℚ` -/

/-- the value of the linear form `(i, q) ↦ q + i·γ` -/
def lin (γ : ℚ) (p : ℕ × ℚ) : ℚ := p.2 + (p.1 : ℚ) * γ

/-- the face of `pts` in direction `γ`: the points where `lin γ` attains its minimum over `pts` -/
def face (pts : Finset (ℕ × ℚ)) (γ : ℚ) : Finset (ℕ × ℚ) :=
  pts.filter fun p => ∀ r ∈ pts, lin γ p ≤ lin γ r

/-- `-γ` is the slope of an edge of the lower convex hull of `pts` -/
def IsSlope (pts : Finset (ℕ × ℚ)) (γ : ℚ) : Prop := 2 ≤ (face pts γ).card

instance (pts : Finset (ℕ × ℚ)) (γ : ℚ) : Decidable (IsSlope pts γ) := by
  unfold IsSlope; infer_instance

/-- the candidate `γ` from pairs of points with distinct abscissae: the `γ` making them tie -/
def cands (pts : Finset (ℕ × ℚ)) : Finset ℚ :=
  ((pts ×ˢ pts).filter fun pr => pr.1.1 ≠ pr.2.1).image
    fun pr => (pr.2.2 - pr.1.2) / ((pr.1.1 : ℚ) - (pr.2.1 : ℚ))

/-- the (finite) set of all `γ` with `IsSlope pts γ` -/
def slopes (pts : Finset (ℕ × ℚ)) : Finset ℚ := (cands pts).filter fun γ => IsSlope pts γ

theorem mem_face {pts : Finset (ℕ × ℚ)} {γ : ℚ} {p : ℕ × ℚ} :
    p ∈ face pts γ ↔ p ∈ pts ∧ ∀ r ∈ pts, lin γ p ≤ lin γ r := by
  unfold face; rw [Finset.mem_filter]

theorem tie_of_mem_face {pts : Finset (ℕ × ℚ)} {γ : ℚ} {p r : ℕ × ℚ}
    (hp : p ∈ face pts γ) (hr : r ∈ face pts γ) : lin γ p = lin γ r :=
  le_antisymm ((mem_face.1 hp).2 r (mem_face.1 hr).1) ((mem_face.1 hr).2 p (mem_face.1 hp).1)

/-- two face points with equal abscissa have equal ordinate -/
theorem eq_of_mem_face {pts : Finset (ℕ × ℚ)} {γ : ℚ} {p r : ℕ × ℚ}
    (hp : p ∈ face pts γ) (hr : r ∈ face pts γ) (h1 : p.1 = r.1) : p = r := by
  have h := tie_of_mem_face hp hr
  unfold lin at h
  rw [h1] at h
  exact Prod.ext h1 (by linarith)

/-- **the slope set is computable**: `γ` is a slope iff it is a candidate with a ≥ 2-point face -/
theorem mem_slopes {pts : Finset (ℕ × ℚ)} {γ : ℚ} : γ ∈ slopes pts ↔ IsSlope pts γ := by
  unfold slopes
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨p, hp, r, hr, hpr⟩ := (Finset.one_lt_card (s := face pts γ)).1 (by unfold IsSlope at h; omega)
  have hne : p.1 ≠ r.1 := fun h1 => hpr (eq_of_mem_face hp hr h1)
  have ht := tie_of_mem_face hp hr
  unfold lin at ht
  unfold cands
  rw [Finset.mem_image]
  refine ⟨(p, r), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(mem_face.1 hp).1, (mem_face.1 hr).1⟩,
    hne⟩, ?_⟩
  have hd : ((p.1 : ℚ) - (r.1 : ℚ)) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  field_simp
  linarith

/-- an `IsSlope` direction gives two points of `pts` with distinct abscissae, tying, and below
every point of `pts` for `lin γ` (the edge) -/
theorem isSlope_iff {pts : Finset (ℕ × ℚ)} {γ : ℚ} :
    IsSlope pts γ ↔ ∃ p ∈ pts, ∃ r ∈ pts, p.1 ≠ r.1 ∧ lin γ p = lin γ r ∧
      ∀ s ∈ pts, lin γ p ≤ lin γ s := by
  constructor
  · intro h
    obtain ⟨p, hp, r, hr, hpr⟩ := (Finset.one_lt_card (s := face pts γ)).1 (by unfold IsSlope at h; omega)
    exact ⟨p, (mem_face.1 hp).1, r, (mem_face.1 hr).1,
      fun h1 => hpr (eq_of_mem_face hp hr h1), tie_of_mem_face hp hr, (mem_face.1 hp).2⟩
  · rintro ⟨p, hp, r, hr, hne, ht, hmin⟩
    have hpf : p ∈ face pts γ := mem_face.2 ⟨hp, hmin⟩
    have hrf : r ∈ face pts γ := mem_face.2 ⟨hr, fun s hs => ht ▸ hmin s hs⟩
    exact Finset.one_lt_card.2 ⟨p, hpf, r, hrf, fun h => hne (congrArg Prod.fst h)⟩

/-! ### the root lemma over a valued field -/

section Valued

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
  [Nontrivial Γ₀]

/-- **two-minimum lemma.** If `z ≠ 0` is a root of `f ≠ 0` over a field with an additive
valuation `v`, then the minimum over the support of `v(a_i z^i)` is attained at two distinct
indices. -/
theorem root_two_min (v : AddValuation L Γ₀) {f : L[X]} (hf : f ≠ 0) {z : L} (hz : z ≠ 0)
    (hroot : f.eval z = 0) :
    ∃ i ∈ f.support, ∃ j ∈ f.support, i ≠ j ∧
      v (f.coeff i * z ^ i) = v (f.coeff j * z ^ j) ∧
      ∀ k ∈ f.support, v (f.coeff i * z ^ i) ≤ v (f.coeff k * z ^ k) := by
  classical
  set t : ℕ → L := fun k => f.coeff k * z ^ k with ht
  have hS : f.support.Nonempty := Polynomial.support_nonempty.2 hf
  obtain ⟨i, hi, hmin⟩ := f.support.exists_min_image (fun k => v (t k)) hS
  have hti : t i ≠ 0 := mul_ne_zero (Polynomial.mem_support_iff.1 hi) (pow_ne_zero _ hz)
  have hvi : v (t i) ≠ ⊤ := (AddValuation.ne_top_iff v).2 hti
  by_contra hno
  push Not at hno
  have hlt : ∀ k ∈ f.support.erase i, v (t i) < v (t k) := by
    intro k hk
    obtain ⟨hki, hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmin k hk) ?_
    intro heq
    obtain ⟨k', hk', hlt'⟩ := hno i hi k hk (Ne.symm hki) heq
    exact absurd (hmin k' hk') (not_le.2 hlt')
  have hsum : f.eval z = t i + ∑ k ∈ f.support.erase i, t k := by
    rw [Finset.add_sum_erase _ _ hi, Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hrest : v (t i) < v (∑ k ∈ f.support.erase i, t k) :=
    AddValuation.map_lt_sum v hvi hlt
  have h1 : v (t i + ∑ k ∈ f.support.erase i, t k) = v (t i) :=
    AddValuation.map_add_eq_of_lt_left v hrest
  rw [← hsum, hroot, AddValuation.map_zero] at h1
  exact hvi h1.symm

end Valued

section RatValued

variable {L : Type*} [Field L]

/-- the Newton point set of `f` under a `WithTop ℚ`-valued valuation: `(i, v(a_i))` over the
support (every `v(a_i)` is finite there) -/
noncomputable def npts (v : AddValuation L (WithTop ℚ)) (f : L[X]) : Finset (ℕ × ℚ) :=
  f.support.image fun i => (i, (v (f.coeff i)).untopD 0)

/-- **root leading exponent = minus a slope.** For `v : L → WithTop ℚ` and a nonzero root `z` of
`f ≠ 0`, the finite value `γ = v(z)` is a slope direction of the lower Newton polygon of `f`:
`IsSlope (npts v f) γ`. -/
theorem root_isSlope (v : AddValuation L (WithTop ℚ)) {f : L[X]} (hf : f ≠ 0) {z : L}
    (hz : z ≠ 0) (hroot : f.eval z = 0) :
    IsSlope (npts v f) ((v z).untopD 0) := by
  classical
  obtain ⟨i, hi, j, hj, hij, heq, hmin⟩ := root_two_min v hf hz hroot
  have hval : ∀ k ∈ f.support, v (f.coeff k * z ^ k) =
      (((v (f.coeff k)).untopD 0 + (k : ℚ) * (v z).untopD 0 : ℚ) : WithTop ℚ) := by
    intro k hk
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1
      ((AddValuation.ne_top_iff v).2 (Polynomial.mem_support_iff.1 hk))
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff v).2 hz)
    rw [AddValuation.map_mul, AddValuation.map_pow, ← ha, ← hc, WithTop.untopD_coe,
      WithTop.untopD_coe, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul]
  rw [isSlope_iff]
  refine ⟨(i, (v (f.coeff i)).untopD 0), Finset.mem_image_of_mem _ hi,
    (j, (v (f.coeff j)).untopD 0), Finset.mem_image_of_mem _ hj, hij, ?_, ?_⟩
  · have := heq
    rw [hval i hi, hval j hj] at this
    dsimp only [lin]
    exact_mod_cast this
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    have := hmin k hk
    rw [hval i hi, hval k hk] at this
    dsimp only [lin]
    exact_mod_cast this

end RatValued

/-- **Puiseux instance.** In `HahnSeries ℚ K` (where the Phase 1 Puiseux roots live), a nonzero root
`z` of `f ≠ 0` has order `-(slope)` of an edge of the lower Newton polygon of `f`, the polygon of
the points `(i, ord a_i)`. -/
theorem hahn_root_isSlope {K : Type*} [Field K] {f : Polynomial (HahnSeries ℚ K)} (hf : f ≠ 0)
    {z : HahnSeries ℚ K} (hz : z ≠ 0) (hroot : f.eval z = 0) :
    IsSlope (npts (HahnSeries.addVal ℚ K) f) z.order := by
  have h := root_isSlope (HahnSeries.addVal ℚ K) hf hz hroot
  rwa [HahnSeries.addVal_apply_of_ne hz, WithTop.untopD_coe] at h

/-! ### the edge polynomial over `K⟦x⟧` -/

/-- the Newton point set of `f ∈ K⟦x⟧[y]`: `(i, ord a_i)` over the support -/
noncomputable def nptsPS {K : Type*} [Field K] (f : Polynomial (PowerSeries K)) :
    Finset (ℕ × ℚ) :=
  f.support.image fun i => (i, (((f.coeff i).order.toNat : ℕ) : ℚ))

/-- the edge polynomial of `f ∈ K⟦x⟧[y]` in direction `γ`: `Σ_{(i,q) ∈ face} lc(a_i) Y^i`, where
`lc(a) = coeff_{ord a}(a)`; its nonzero roots give the leading coefficients of the roots with
leading exponent `γ` (classical; the root statement is `EdgeRoot` in `W32P43.Corner`). -/
noncomputable def edgePoly {K : Type*} [Field K] (f : Polynomial (PowerSeries K)) (γ : ℚ) :
    Polynomial K :=
  ∑ p ∈ face (nptsPS f) γ,
    Polynomial.monomial p.1 (PowerSeries.coeff (f.coeff p.1).order.toNat (f.coeff p.1))

/-! ### non-vacuity witness: `y² - x` over `ℚ`, face at `γ = 1/2` -/

/-- `{(0,1), (2,0)}` is the Newton point set of `y² - x`; its only slope direction is `γ = 1/2`
(roots `±x^{1/2}`); `γ = 1` is NOT a slope. -/
theorem witness_y2_x :
    slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) = {1 / 2} := by decide +kernel

end W32P43.Newton
