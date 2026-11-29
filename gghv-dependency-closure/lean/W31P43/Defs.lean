/-
W31-P43 (Theorem R wave 31) — Phase A, file 1: the [GGV5] combinatorics (arXiv:1708.07936 §3–§4),
written as Prop-level definitions straight from the printed Definitions, plus a computable
generator. FRESH CODE (no repo code, no earlier-leg code copied).

Conventions (all integers, ℤ):
* a corner (a≀l, b) is `Cn.mk a l b`; its geometric realisation is (a/l, b).
* an edge (𝒜,𝒜') of two corners of the same level l is `Ed.mk l a b a' b'`.
* every rational quantity of the paper is cleared of denominators; each clearing is listed in the
  statement-faithfulness table of REPORT.md.
* condition (4) of Def "valid edges" ("A' is a possible last lower corner") is the predicate
  parameter `PL` — never an axiom.
-/
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.GCD

set_option autoImplicit false

namespace W31P43

structure Cn where
  a : ℤ
  l : ℤ
  b : ℤ
deriving DecidableEq, Repr

structure Ed where
  l : ℤ
  a : ℤ
  b : ℤ
  a' : ℤ
  b' : ℤ
deriving DecidableEq, Repr

/-- [GGV1] (1401.1784) eq. (val): `dir(r/l, s)`, the unique `(ρ,σ)` with `gcd = 1`, `ρ+σ > 0`,
`ρ r/l + σ s = 0` (for `(r/l,s) ∉ ℤ(1,1)`). -/
def dirP (l r s : ℤ) : ℤ × ℤ :=
  let d : ℤ := (Int.gcd r (l * s) : ℤ)
  if r - l * s > 0 then (-(l * s) / d, r / d) else (l * s / d, -r / d)

/-- `(ρ,σ) ∈ I = ](1,-1),(1,0)]` (directions with `ρ+σ>0`). -/
def inI (p : ℤ × ℤ) : Prop := 0 < p.1 ∧ p.2 ≤ 0 ∧ 0 < p.1 + p.2

/-- the order of directions: `u < v` -/
def dlt (u v : ℤ × ℤ) : Prop := 0 < u.1 * v.2 - u.2 * v.1

instance (p : ℤ × ℤ) : Decidable (inI p) := by unfold inI; infer_instance
instance (u v : ℤ × ℤ) : Decidable (dlt u v) := by unfold dlt; infer_instance

namespace Ed

/-- `dir(A - A')` -/
def dir (e : Ed) : ℤ × ℤ := dirP e.l (e.a - e.a') (e.b - e.b')
def d (e : Ed) : ℤ := (Int.gcd e.a e.b : ℤ)
def ab (e : Ed) : ℤ := e.a / e.d
def bb (e : Ed) : ℤ := e.b / e.d
def ρ (e : Ed) : ℤ := e.dir.1
def σ (e : Ed) : ℤ := e.dir.2

/-- condition (3) of Def "valid edges", witness `μ`: `ℱ = μ(ā≀l, b̄) ∈ ℕ_(l)×ℕ`,
`μ ≤ l(bl−a) + 1/b̄`, `d ∤ μ`, `v_{ρ,σ}(ℱ) = ρ+σ`, and `μ < d` if `l = 1`. -/
def Mu3 (e : Ed) (μ : ℤ) : Prop :=
  1 ≤ μ ∧ μ * e.bb ≤ e.l * (e.b * e.l - e.a) * e.bb + 1 ∧ ¬ (e.d ∣ μ) ∧ (e.l = 1 → μ < e.d) ∧
    1 ≤ μ * e.ab ∧ 1 ≤ μ * e.bb ∧ μ * (e.ρ * e.ab + e.σ * e.l * e.bb) = e.l * (e.ρ + e.σ)

/-- Def "valid edges" (1)–(4), condition (4) as the parameter `PL`. -/
def Valid (PL : ℤ → ℤ → Prop) (e : Ed) : Prop :=
  1 ≤ e.l ∧ 1 ≤ e.a ∧ 0 ≤ e.b ∧ 1 ≤ e.a' ∧ 0 ≤ e.b' ∧ (e.a ≠ e.a' ∨ e.b ≠ e.b') ∧
  inI e.dir ∧
  e.a' ≠ e.l * e.b' ∧ e.a < e.l * e.b ∧ e.a - e.l * e.b < e.a' - e.l * e.b' ∧
  (∃ μ, e.Mu3 μ) ∧
  (e.l = 1 → e.a' > e.b' → PL e.a' e.b')

/-- `Valid` with the witness `μ` of condition (3) fixed (generator use only). -/
def ValidM (PL : ℤ → ℤ → Prop) (e : Ed) (μ : ℤ) : Prop :=
  1 ≤ e.l ∧ 1 ≤ e.a ∧ 0 ≤ e.b ∧ 1 ≤ e.a' ∧ 0 ≤ e.b' ∧ (e.a ≠ e.a' ∨ e.b ≠ e.b') ∧
  inI e.dir ∧
  e.a' ≠ e.l * e.b' ∧ e.a < e.l * e.b ∧ e.a - e.l * e.b < e.a' - e.l * e.b' ∧
  e.Mu3 μ ∧
  (e.l = 1 → e.a' > e.b' → PL e.a' e.b')

/-- `gap(ρ,l) = ρ / gcd(ρ,l)` -/
def gap (e : Ed) : ℤ := e.ρ / (Int.gcd e.ρ e.l : ℤ)

/-- Def "valid edges", last sentence: simple. (`μ` is unique by Remark "zazaza".) -/
def Simple (e : Ed) : Prop :=
  ∃ μ, e.Mu3 μ ∧ μ * e.bb - 1 = e.gap ∧ (e.gap > 1 ∨ e.b' > 0)

/-- `l₁ = lcm(l, ρ)` -/
def l1 (e : Ed) : ℤ := (Int.lcm e.l e.ρ : ℤ)
/-- `γ_max = min((b−b')/gap, b−1)` -/
def gmax (e : Ed) : ℤ := min ((e.b - e.b') / e.gap) (e.b - 1)
/-- `a₁ = a l₁/l + (γ−b)(−σ l₁/ρ)` (both divisions exact since `l ∣ l₁`, `ρ ∣ l₁`). -/
def aγ (e : Ed) (γ : ℤ) : ℤ := e.a * (e.l1 / e.l) + (e.b - γ) * e.σ * (e.l1 / e.ρ)

/-- `γ ∈ Γ(𝒜,𝒜')` -/
def InGamma (e : Ed) (γ : ℤ) : Prop :=
  (e.Simple ∧ γ = e.gmax) ∨ (¬ e.Simple ∧ e.b' ≤ γ ∧ γ ≤ e.gmax)

/-- Def "admisible": `𝒜_(γ)` admissible. (`l₁ − a₁/b₁ > 1 ⟺ l₁b₁ − a₁ > b₁` for `b₁ > 0`.) -/
def AdmG (e : Ed) (γ : ℤ) : Prop :=
  e.aγ γ < e.l1 * γ ∧ (e.l1 * γ - e.aγ γ > γ ∨ Int.gcd (e.aγ γ) γ > 1)

/-- Def "generated". -/
def Gen (e : Ed) (A1 : Cn) : Prop :=
  1 ≤ A1.a ∧ 1 ≤ A1.b ∧
  ((A1 = ⟨e.a', e.l, e.b'⟩ ∧ e.a' < e.l * e.b') ∨
   (e.a' > e.l * e.b' ∧ ∃ γ, e.InGamma γ ∧ e.AdmG γ ∧ A1 = ⟨e.aγ γ, e.l1, γ⟩))

/-- `v_{ρ,σ}(A)` scaled by `l` -/
def V (e : Ed) : ℤ := e.ρ * e.a + e.σ * e.l * e.b
/-- `q` of eq. (q_k): denominator of `(ρ+σ)/v_{ρ,σ}(A)` in lowest terms -/
def q (e : Ed) : ℤ := e.V / (Int.gcd (e.l * (e.ρ + e.σ)) e.V : ℤ)

end Ed

/-- Def "final corner" (`l − a/b > 1`, `b ≥ 1`). -/
def Final (A : Cn) : Prop := 1 ≤ A.b ∧ A.l * A.b - A.a > A.b

instance (A : Cn) : Decidable (Final A) := by unfold Final; infer_instance

/-- Def "child". -/
def Child (PL : ℤ → ℤ → Prop) (e e1 : Ed) : Prop :=
  e1.Valid PL ∧ dlt e1.dir e.dir ∧ e.Gen ⟨e1.a, e1.l, e1.b⟩

/-- a chain `(𝒞₀,…,𝒞ⱼ,𝒜ⱼ₊₁)` -/
structure Ch where
  es : List Ed
  fin : Cn
deriving DecidableEq, Repr

def Chained (PL : ℤ → ℤ → Prop) : List Ed → Cn → Prop
  | [], _ => False
  | [e], F => e.Gen F
  | e :: e1 :: rest, F => Child PL e e1 ∧ Chained PL (e1 :: rest) F

/-- Def "complete chain". -/
def Complete (PL : ℤ → ℤ → Prop) (c : Ch) : Prop :=
  (∀ e ∈ c.es, e.Valid PL) ∧ Chained PL c.es c.fin ∧ Final c.fin ∧
  ∃ e0, c.es.head? = some e0 ∧ e0.l = 1

def dflt : Ed := ⟨1, 0, 0, 0, 0⟩

/-- `D_h^{(i)} = gcd((b_h−b'_h)/gap, b_h, b_{h+1}, a_h l_i/l_h, a'_h l_i/l_h)` -/
def Dhi (c : Ch) (h i : ℕ) : ℤ :=
  let eh := c.es.getD h dflt
  let eh1 := c.es.getD (h + 1) dflt
  let ei := c.es.getD i dflt
  (Int.gcd (Int.gcd (Int.gcd (Int.gcd ((eh.b - eh.b') / eh.gap) eh.b) eh1.b)
    (eh.a * ei.l / eh.l)) (eh.a' * ei.l / eh.l) : ℤ)

/-- Def "cond div": admissible complete chain (the arithmetic part). -/
def Adm (c : Ch) : Prop :=
  ∀ h < c.es.length, ∀ i < c.es.length, h < i →
    (c.es.getD i dflt).q ∣ Dhi c h i ∧ ¬ ((c.es.getD h dflt).q ∣ (c.es.getD i dflt).q) ∧
    i - h ≤ (Dhi c h i).natAbs.primeFactors.card

/-- the weakened arithmetic condition used by the generator (drops `#PF`; weaker ⇒ superset). -/
def AdmW (c : Ch) : Prop :=
  ∀ h < c.es.length, ∀ i < c.es.length, h < i →
    (c.es.getD i dflt).q ∣ Dhi c h i ∧ ¬ ((c.es.getD h dflt).q ∣ (c.es.getD i dflt).q)

instance (c : Ch) : Decidable (AdmW c) := by unfold AdmW; infer_instance

/-- Def "mn families": `(m,n) ∈ MN_k(𝒜)`, `k ∈ I(𝒜)`. -/
def MNk (F : Cn) (k m n : ℤ) : Prop :=
  1 ≤ k ∧ k * F.b < F.l * F.b - F.a ∧
  Int.gcd F.b ((F.b * F.l - F.a) / (Int.gcd k (F.b * F.l - F.a) : ℤ)) = 1 ∧
  1 < m ∧ 1 < n ∧ Int.gcd m n = 1 ∧ (m + n) * F.b * k - n * (F.b * F.l - F.a) = k

instance (F : Cn) (k m n : ℤ) : Decidable (MNk F k m n) := by unfold MNk; infer_instance

/-! ## computable generator -/

def irange (lo hi : ℤ) : List ℤ := (List.range (hi - lo + 1).toNat).map (fun k : ℕ => lo + (k : ℤ))

/-- bounded form of `∃ μ, Mu3 e μ` -/
def muMax (e : Ed) : ℤ := (e.l * (e.b * e.l - e.a) * e.bb + 1) / e.bb

end W31P43
