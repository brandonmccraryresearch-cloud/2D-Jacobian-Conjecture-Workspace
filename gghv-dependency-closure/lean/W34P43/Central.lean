/-
W34-P43 — Lean STATEMENT (not a proof) of [GGV1] (arXiv:1401.1784v3) Theorem "central" (TeX l.826,
= Thm 2.6 by the shared section counter: Prop 2.1, Lemma 2.2, Prop 2.3, Prop 2.4, Remark 2.5, Thm 2.6),
POLYNOMIAL CASE (P, Q ∈ L = K[x,y], i.e. l = 1 and item (1) "F ∈ L"), main equation (eq central) plus
item (4).  `Central26 K` is a `def : Prop`; nothing here assumes it.  Differences: REPORT.md §Thm 2.6.
-/
import W34P43.Paper

set_option autoImplicit false

namespace W34P43
open W32P43 MvPolynomial

section
variable {K : Type*} [Field K]

/-- `v_{ρ,σ}(P)` (0 for P = 0) -/
noncomputable def vW (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : ℤ :=
  if h : P.support.Nonempty then P.support.sup' h (fun m => ρ * (m 0 : ℤ) + σ * (m 1 : ℤ)) else 0

/-- `ℓ_{ρ,σ}(P)`: the (ρ,σ)-leading form -/
noncomputable def lead (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ m ∈ P.support.filter (fun m => ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) = vW ρ σ P), monomial m (P.coeff m)

end

/-- [GGV1] Thm "central" (2.6), polynomial case: char 0, `(ρ,σ) ∈ 𝔙_{>0}` (gcd 1, ρ+σ > 0),
`v_{ρ,σ}(P) > 0`, `[P,Q] ∈ K^×` ⇒ ∃ `G₀ ∈ K[P,Q] ∖ {0}` and a (ρ,σ)-homogeneous `F ∈ L` with
`v(F) = ρ+σ`, `[F, ℓP] = ℓP`, `[ℓG₀, ℓP]·F = ℓG₀·ℓP`, and item (4): `st(P), en(P) ≁ (1,1)`
(stated for the support points of `ℓP` of extremal y-exponent). -/
def Central26 (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ (ρ σ : ℤ) (P Q : MvPolynomial (Fin 2) K), Int.gcd ρ σ = 1 → 0 < ρ + σ → 0 < vW ρ σ P →
    (∃ c : K, c ≠ 0 ∧ Jac K P Q = C c) →
    (∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)), G₀ ≠ 0 ∧
      ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ HomD K ρ σ (ρ + σ) F ∧
        Jac K F (lead ρ σ P) = lead ρ σ P ∧
        Jac K (lead ρ σ G₀) (lead ρ σ P) * F = lead ρ σ G₀ * lead ρ σ P) ∧
    (∀ st en : ℤ × ℤ, StEn K (lead ρ σ P) st en → st.1 ≠ st.2 ∧ en.1 ≠ en.2)

end W34P43
