/-
W34-P43 — the paper predicate "possible last lower corner" of [GGV2] (arXiv:1605.09430) Def
"cadena admisible" (TeX l.854; Def 3.15) + Def "pllc" (l.911; Def 3.17), over the REAL polynomial ring
`L = K[x,y] = MvPolynomial (Fin 2) K` ([GGV1] Introduction l.173–181: `L := K[x,y]`).  FRESH CODE.

Encoding (every difference from the printed definition is listed in REPORT.md §Paper):
* `HomD ρ σ d R` : every support monomial `x^a y^b` of `R` has `ρa + σb = d` (homogeneity).
* `StEn R st en` : `st`, `en` are support points of `R` with minimal / maximal y-exponent
  (= st_{ρ,σ}, en_{ρ,σ} for ρ > 0, cf. [GGV2] Remark "gap" l.700: R = x^{u/l} y^v f(z), f(0) ≠ 0).
* `Wit K ρ σ st en` : conditions (3), (4), (5), (8): R, G ∈ L homogeneous, R non-monomial (st ≠ en),
  st(R) = st, en(R) = en, `[G,R] = R^i` with `i ≥ 1`, bracket = `W32P43.Jac` (∂ₓG∂ᵧR − ∂ᵧG∂ₓR).
* `InDir ρ σ` : `(ρ,σ) ∈ 𝔙 ∩ ](0,-1),(1,-1)[` : gcd = 1, ρ > 0, ρ + σ < 0.
* `AdmP K` : end points of admissible chains; condition (2) (increasing directions) is DROPPED, which
  only ENLARGES the predicate (harmless for `PLpaper ⊆ PLabs` and for `genCore_mono`).
* `FinDir312 K` : NAMED PREMISE = [GGV2] Prop "finitas direcciones" at ℓ = 1, l = 1, with its
  "Moreover" clause (case (1) excluded when v_{1,-2}(en) ≤ 0), conclusion weakened to `FinDirData`.
-/
import W34P43.Bridge

set_option autoImplicit false

namespace W34P43
open W31P43 W32P43 W33P43 MvPolynomial

section
variable (K : Type*) [Field K]

def HomD (ρ σ d : ℤ) (R : MvPolynomial (Fin 2) K) : Prop :=
  ∀ m ∈ R.support, ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) = d

def StEn (R : MvPolynomial (Fin 2) K) (st en : ℤ × ℤ) : Prop :=
  (∃ m ∈ R.support, ((m 0 : ℤ), (m 1 : ℤ)) = st) ∧ (∃ m ∈ R.support, ((m 0 : ℤ), (m 1 : ℤ)) = en) ∧
    ∀ m ∈ R.support, st.2 ≤ (m 1 : ℤ) ∧ (m 1 : ℤ) ≤ en.2

def Wit (ρ σ : ℤ) (st en : ℤ × ℤ) : Prop :=
  ∃ (R G : MvPolynomial (Fin 2) K) (d e : ℤ) (i : ℕ), 0 < i ∧ HomD K ρ σ d R ∧ HomD K ρ σ e G ∧
    StEn K R st en ∧ st ≠ en ∧ Jac K G R = R ^ i

def InDir (ρ σ : ℤ) : Prop := Int.gcd ρ σ = 1 ∧ 0 < ρ ∧ ρ + σ < 0

/-- end points of [GGV2] admissible chains (condition (2) dropped) -/
inductive AdmP : ℤ → ℤ → Prop
  | base (l : ℤ) (hl : 1 ≤ l) : AdmP l 0
  | step {α β α' β' ρ σ : ℤ} : AdmP α β → InDir ρ σ → Wit K ρ σ (α, β) (α', β') →
      0 < α' - β' → ρ ≤ ρ * α' + σ * β' → AdmP α' β'

/-- the paper's "possible last lower corner" predicate -/
def PLpaper (a b : ℤ) : Prop := AdmP K a b

/-- **NAMED PREMISE** [GGV2] Prop "finitas direcciones" (Prop 3.12) at ℓ = 1, l = 1, cases (2)/(3)
(case (1) excluded by its "Moreover" clause since `v_{1,-2}(en) ≤ 0`).  `u = v_{ρ,σ}(R) = ρα + σβ`. -/
def FinDir312 : Prop :=
  ∀ ρ σ α β α' β' : ℤ, InDir ρ σ → Wit K ρ σ (α, β) (α', β') →
    0 < ρ * α + σ * β + ρ + σ → α' - 2 * β' ≤ 0 → FinDirData ρ σ α β α' β'

end

/-- edge geometry of a witness (kernel): st and en lie on one (ρ,σ)-line, en strictly above st,
coordinates non-negative. -/
theorem stEn_geo {K : Type*} [Field K] {ρ σ α β α' β' : ℤ} (hρ : 0 < ρ)
    (hw : Wit K ρ σ (α, β) (α', β')) :
    ρ * (α' - α) + σ * (β' - β) = 0 ∧ β < β' ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ α' ∧ 0 ≤ β' := by
  obtain ⟨R, G, d, e, i, -, hR, -, ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩, hb⟩, hne, -⟩ := hw
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  subst h1a h1b h2a h2b
  have e1 := hR m1 hm1
  have e2 := hR m2 hm2
  have hle := (hb m2 hm2).1
  dsimp only at hle
  have hedge : ρ * ((m2 0 : ℤ) - (m1 0 : ℤ)) + σ * ((m2 1 : ℤ) - (m1 1 : ℤ)) = 0 := by
    linear_combination e2 - e1
  refine ⟨hedge, ?_, by positivity, by positivity, by positivity, by positivity⟩
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    apply hne
    have h0 : ρ * ((m2 0 : ℤ) - (m1 0 : ℤ)) = 0 := by
      rw [h] at hedge; linear_combination hedge
    have ha : (m2 0 : ℤ) = (m1 0 : ℤ) := by
      rcases mul_eq_zero.mp h0 with h0 | h0
      · omega
      · omega
    rw [ha, h]

/-- **`PLpaper ⊆ PLabs`, conditional on the named premise `FinDir312 K`** (kernel). -/
theorem plPaper_sub_plabs {K : Type*} [Field K] (hF : FinDir312 K) :
    ∀ a b : ℤ, PLpaper K a b → PLabs a b := by
  intro a b h
  induction h with
  | base l hl => exact Reach.base l hl
  | @step α β α' β' ρ σ _ hdir hw hpos hv ih =>
    obtain ⟨hg1, hρ, hρσ⟩ := hdir
    obtain ⟨hedge, hβ, -, hβ0, hα'0, hβ'0⟩ := stEn_geo hρ hw
    refine Reach.step ih ⟨hα'0, hβ'0, fun h12 => ?_⟩
    have hl1 := ell1_step hρ hρσ (by omega) h12 hv
    have hu : 0 < ρ * α + σ * β + ρ + σ := by linarith
    exact finStep_of_data hρ hβ0 hedge hβ (hF ρ σ α β α' β' ⟨hg1, hρ, hρσ⟩ hw hu h12)

/-- **Prop 4.3 ≤ 150 from the paper predicate** (kernel), CONDITIONAL on `FinDir312 K` and on
`GenCore K (PLpaper K)` (P1 layers (i)+(ii) with condition (4) = the paper's pllc). -/
theorem prop43_le150_paper {K : Type*} [Field K] [CharZero K] (hF : FinDir312 K)
    (hG : GenCore K (PLpaper K)) {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey :=
  prop43_le150_of_sub (plPaper_sub_plabs hF) hG hPQ

/-- target (4) reduction (kernel): P1 layers (i)+(ii) with the PAPER's condition (4), plus the named
premise `FinDir312`, give `GenCore K PLabs` (the predicate used by `prop43_le150`). -/
theorem genCore_abs_of_paper {K : Type*} [Field K] (hF : FinDir312 K)
    (hG : GenCore K (PLpaper K)) : GenCore K PLabs :=
  genCore_mono (plPaper_sub_plabs hF) hG

/-- non-vacuity: `(1,0)` and every `(l,0)` are paper pllc's (chains of length 0). -/
theorem plPaper_base {K : Type*} [Field K] (l : ℤ) (hl : 1 ≤ l) : PLpaper K l 0 := AdmP.base l hl

end W34P43
