/-
W34-P43 — the polynomial core of [GGV2] Prop "finitas direcciones" (Prop 3.12), univariate part.
FRESH CODE.  For `R = x^{u/ρ} r(z)`, `G = x^{v/ρ} g(z)`, `[G,R] = R^i` the paper's eq. "ecuacion de
multiplicidad" (TeX l.537) reads `v·g·r' − u·r·g' = ρ·r^i` (dehomogenised).  Here:
* `mult_eq`  : for ANY field, at a root `a` of `r` with multiplicities `s ≥ 1` (in r), `t` (in g):
               `v s − u t = 0` (in K) or `s + t = s·i + 1`  (= eq. (eq2) of the proof, l.752).
* `rootStep` : (over ℚ) if `u t = v s`, `v = (i−1)u + ρ + σ` (GGV1 Prop 1.13), `u > 0`, `ρ+σ < 0` and the
               ℓ = 1 hypothesis `u + ρ + σ > 0`, then `t' := s(i−1) − t` satisfies `0 < t' < s` and
               `v_{ρ,σ}(t'·st + s(1,1)) = 0` with `u = v_{ρ,σ}(st)` — the case-(2) data with `ϑ = s`
               (l.763–785), except the bound `s ≤ N₁` (gap/expand step, l.787–795, NOT here).
-/
import Mathlib

set_option autoImplicit false

namespace W34P43
open Polynomial

/-- **Multiplicity equation** (any field). -/
theorem mult_eq {K : Type*} [Field K] (r g : K[X]) (u v ρ : K) (i : ℕ) (hρ : ρ ≠ 0) (hr : r ≠ 0)
    (hg : g ≠ 0) (heq : C v * g * derivative r - C u * r * derivative g = C ρ * r ^ i) (a : K)
    (hs : 0 < rootMultiplicity a r) :
    v * (rootMultiplicity a r : K) - u * (rootMultiplicity a g : K) = 0 ∨
      rootMultiplicity a r + rootMultiplicity a g = rootMultiplicity a r * i + 1 := by
  by_cases hc : v * (rootMultiplicity a r : K) - u * (rootMultiplicity a g : K) = 0
  · exact Or.inl hc
  right
  obtain ⟨r1, hr1, hr1n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  obtain ⟨g1, hg1, hg1n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg a
  generalize hsd : rootMultiplicity a r = s at hs hc hr1 ⊢
  generalize htd : rootMultiplicity a g = t at hc hg1 ⊢
  have hr1a : r1.eval a ≠ 0 := fun h => hr1n (dvd_iff_isRoot.mpr h)
  have hg1a : g1.eval a ≠ 0 := fun h => hg1n (dvd_iff_isRoot.mpr h)
  obtain ⟨s1, rfl⟩ : ∃ s1, s = s1 + 1 := ⟨s - 1, by omega⟩
  subst hr1 hg1
  have hL : C v * ((X - C a) ^ t * g1) * derivative ((X - C a) ^ (s1 + 1) * r1) -
      C u * ((X - C a) ^ (s1 + 1) * r1) * derivative ((X - C a) ^ t * g1) =
      (X - C a) ^ (s1 + t) * (C (v * ((s1 + 1 : ℕ) : K) - u * (t : K)) * r1 * g1 +
        (X - C a) * (C v * g1 * derivative r1 - C u * r1 * derivative g1)) := by
    cases t with
    | zero =>
      simp only [pow_zero, one_mul, add_zero, derivative_mul, derivative_pow_succ,
        derivative_X_sub_C, derivative_X, derivative_C, Nat.cast_zero, mul_zero, sub_zero, mul_one, map_sub, map_mul,
        map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    | succ t1 =>
      simp only [derivative_mul, derivative_pow_succ, derivative_X_sub_C, derivative_X, derivative_C,
        sub_zero, mul_one, map_sub,
        map_mul, map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one, Nat.cast_succ]
      ring
  have hne1 : C ρ * r1 ^ i ≠ 0 := by
    apply mul_ne_zero (by simpa using hρ)
    exact pow_ne_zero _ (fun h => hr1a (by simp [h]))
  have hR : C ρ * ((X - C a) ^ (s1 + 1) * r1) ^ i = (X - C a) ^ ((s1 + 1) * i) * (C ρ * r1 ^ i) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [hL, hR] at heq
  have hRne : (X - C a) ^ ((s1 + 1) * i) * (C ρ * r1 ^ i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) hne1
  have hLne : (X - C a) ^ (s1 + t) * (C (v * ((s1 + 1 : ℕ) : K) - u * (t : K)) * r1 * g1 +
        (X - C a) * (C v * g1 * derivative r1 - C u * r1 * derivative g1)) ≠ 0 := heq ▸ hRne
  have hE : ¬ IsRoot (C (v * ((s1 + 1 : ℕ) : K) - u * (t : K)) * r1 * g1 +
        (X - C a) * (C v * g1 * derivative r1 - C u * r1 * derivative g1)) a := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero hc hr1a) hg1a
  have hE2 : ¬ IsRoot (C ρ * r1 ^ i) a := by
    simp only [IsRoot, eval_mul, eval_C, eval_pow]
    exact mul_ne_zero hρ (pow_ne_zero _ hr1a)
  have key := congrArg (rootMultiplicity a) heq
  rw [rootMultiplicity_mul hLne, rootMultiplicity_mul hRne, rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hE, rootMultiplicity_eq_zero hE2,
    add_zero, add_zero] at key
  rw [← key]
  omega

/-- **Root step** (over ℚ): from `u t = v s` and Prop 1.13's `v = (i−1)u + ρ + σ`, at `ℓ = 1`. -/
theorem rootStep {u v ρ σ α β : ℚ} {s t i : ℕ} (hu : 0 < u) (hs : 0 < s) (hρσ : ρ + σ < 0)
    (h1 : 0 < u + ρ + σ) (hv : v = ((i : ℚ) - 1) * u + ρ + σ) (hut : u * t = v * s)
    (hst : u = ρ * α + σ * β) :
    0 < (s : ℚ) * ((i : ℚ) - 1) - t ∧ (s : ℚ) * ((i : ℚ) - 1) - t < s ∧
      ρ * (((s : ℚ) * ((i : ℚ) - 1) - t) * α + s) + σ * (((s : ℚ) * ((i : ℚ) - 1) - t) * β + s) = 0 := by
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hT : ((s : ℚ) * ((i : ℚ) - 1) - t) * u = -((s : ℚ) * (ρ + σ)) := by
    linear_combination (-1 : ℚ) * hut + (-(s : ℚ)) * hv
  have hpos : 0 < -((s : ℚ) * (ρ + σ)) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    push_neg at hn
    nlinarith
  · have hlt : ((s : ℚ) * ((i : ℚ) - 1) - t) * u < (s : ℚ) * u := by
      rw [hT]; nlinarith
    exact lt_of_mul_lt_mul_right hlt hu.le
  · linear_combination hT - ((s : ℚ) * ((i : ℚ) - 1) - t) * hst

end W34P43
