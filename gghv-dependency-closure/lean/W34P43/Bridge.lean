/-
W34-P43 (Theorem R wave 34) — the arithmetic bridge from [GGV2] (arXiv:1605.09430) Prop
"finitas direcciones" (TeX l.720; = Prop 3.12 per W34-LIT) case (2)/(3) data at ℓ = 1, l = 1, to the
W33-P43 abstract step `W33P43.FinStep`.  FRESH CODE.
* `ell1_step`  : Remark "para prop 2.18" (l.936; Remark 3.24): v ≥ ρ and v_{1,-2}(en) ≤ 0 ⇒ v+ρ+σ > 0,
                 i.e. the ℓ = 1 hypothesis of Prop 3.12 (the paper says "arguing as in Remark ..").
* `n1_eq_gcd`  : at l = 1, N₁ = ν₁ / gap(ρ,1) = gcd(en − st) (Notation l.705 + Remark "gap").
* `finStep_of_data` : case (2)/(3) data + the edge geometry of st/en ⇒ eq. "paquito" with ζ ∈ ℚ_{>0}
                 DERIVED (the printed Lemma "para la cota", l.951/l.973, asserts ζ without derivation).
-/
import W33P43.Cota

set_option autoImplicit false

namespace W34P43
open W33P43

/-- [GGV2] Remark "para prop 2.18" (ℓ = 1 step), at the end point `(a,b) = en`, direction in
`](0,-1),(1,-1)[` (ρ > 0, ρ+σ < 0): if `a > b`, `v_{1,-2}(a,b) ≤ 0` and `v_{ρ,σ}(a,b) ≥ ρ` then
`v_{ρ,σ}(a,b) + ρ + σ > 0`. -/
theorem ell1_step {ρ σ a b : ℤ} (hρ : 0 < ρ) (hρσ : ρ + σ < 0) (hab : b < a)
    (h12 : a - 2 * b ≤ 0) (hv : ρ ≤ ρ * a + σ * b) : 0 < ρ * a + σ * b + ρ + σ := by
  have h1 : (2 * ρ + σ) * (a - b) = (ρ + σ) * (a - 2 * b) + (ρ * a + σ * b) := by ring
  have h2 : 0 ≤ (ρ + σ) * (a - 2 * b) := by nlinarith
  have h3 : 0 < (2 * ρ + σ) * (a - b) := by linarith
  have h4 : 0 < 2 * ρ + σ := by
    by_contra h
    push_neg at h
    have hab' : 0 < a - b := by omega
    nlinarith
  linarith

/-- at `l = 1`: if `ρ · gcd(a,b) = b` (the paper's `ρ = b/d`, `d = gcd(a,b)`) and `b ≠ 0`, then
`N₁ = b / gap(ρ,1) = b / ρ = gcd(a,b)`. -/
theorem n1_eq_gcd {a b ρ : ℤ} (hb : b ≠ 0) (hρ : ρ * (Int.gcd a b : ℤ) = b) :
    b / ρ = (Int.gcd a b : ℤ) := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    simp at hρ
    exact hb hρ.symm
  calc b / ρ = ρ * (Int.gcd a b : ℤ) / ρ := by rw [hρ]
    _ = (Int.gcd a b : ℤ) := Int.mul_ediv_cancel_left _ hρ0

/-- [GGV2] Prop "finitas direcciones" case (2)/(3) data at `ℓ = 1`:
`ϑ, t' ∈ ℕ`, `0 < t' < ϑ`, `v_{ρ,σ}(t'·st + ϑ(1,1)) = 0` (the content of `(ρ,σ) = −dir(t' st + ϑ(1,1))`,
kept as the linear equation only — a WEAKER hypothesis), and `ϑ ≤ N₁ = gcd(en − st)` (case (2)) or
`ϑ ∣ N₂ = gcd(st)` (case (3)). -/
def FinDirData (ρ σ α β α' β' : ℤ) : Prop :=
  ∃ ϑ t' : ℕ, 0 < t' ∧ t' < ϑ ∧ ρ * ((t' : ℤ) * α + ϑ) + σ * ((t' : ℤ) * β + ϑ) = 0 ∧
    (ϑ ≤ Int.gcd (α' - α) (β' - β) ∨ ϑ ∣ Int.gcd α β)

/-- **The bridge** (st = (α,β) → en = (α',β') on a (ρ,σ)-edge, ρ > 0, en above st):
finitas-direcciones data ⇒ `FinStep` (eq. "paquito" with `ζ = (β'−β)/(β+ϑ/t') > 0`). -/
theorem finStep_of_data {ρ σ α β α' β' : ℤ} (hρ : 0 < ρ) (hβ0 : 0 ≤ β)
    (hedge : ρ * (α' - α) + σ * (β' - β) = 0) (hβ : β < β')
    (h : FinDirData ρ σ α β α' β') : FinStep α β α' β' := by
  obtain ⟨ϑ, t', ht0, htϑ, hdir, hcase⟩ := h
  have ht0q : (0 : ℚ) < t' := by exact_mod_cast ht0
  have hβ0q : (0 : ℚ) ≤ β := by exact_mod_cast hβ0
  have hββ : (β : ℚ) < β' := by exact_mod_cast hβ
  have hρq : (ρ : ℚ) ≠ 0 := by exact_mod_cast hρ.ne'
  have he : (ρ : ℚ) * (α' - α) + σ * (β' - β) = 0 := by exact_mod_cast hedge
  have hd : (ρ : ℚ) * (t' * α + ϑ) + σ * (t' * β + ϑ) = 0 := by exact_mod_cast hdir
  have hw : (t' : ℚ) * ((ϑ : ℚ) / t') = ϑ := by field_simp
  have hwpos : (0 : ℚ) < (ϑ : ℚ) / t' := by
    have : (0 : ℚ) < ϑ := by exact_mod_cast (lt_trans ht0 htϑ)
    positivity
  generalize hW : (ϑ : ℚ) / t' = w at hw hwpos
  have hk0 : (t' : ℚ) * (ρ * (α + w) + σ * (β + w)) = 0 := by
    linear_combination hd + ((ρ : ℚ) + σ) * hw
  have hk : (ρ : ℚ) * (α + w) + σ * (β + w) = 0 :=
    (mul_eq_zero.mp hk0).resolve_left ht0q.ne'
  have hD : (0 : ℚ) < β + w := by linarith
  have hA : ((β' : ℚ) - β) / (β + w) * (α + w) = α' - α := by
    rw [div_mul_eq_mul_div, div_eq_iff hD.ne']
    apply mul_left_cancel₀ hρq
    linear_combination ((β' : ℚ) - β) * hk - ((β : ℚ) + w) * he
  have hB : ((β' : ℚ) - β) / (β + w) * (β + w) = β' - β := by
    rw [div_mul_eq_mul_div, div_eq_iff hD.ne']
  refine ⟨((β' : ℚ) - β) / (β + w), ϑ, t', div_pos (by linarith) hD, ht0, htϑ, ?_, ?_, hcase⟩
  · rw [← hW] at hA; rw [← hW]; linarith
  · rw [← hW] at hB; rw [← hW]; linarith

end W34P43
