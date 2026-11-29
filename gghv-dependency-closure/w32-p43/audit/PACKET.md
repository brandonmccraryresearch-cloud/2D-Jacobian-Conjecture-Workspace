# W32-P43 faithfulness audit packet (FROZEN, NOT SENT)

For each item: a Lean definition and the printed source it claims to transcribe. For each item,
answer FAITHFUL or NOT FAITHFUL, and if not, say exactly which clause differs and how.
Sources: arXiv:1708.07936 ([GGV5]), arXiv:1401.1784 ([GGV1]), arXiv:1605.09430 ([GGV2]), free arXiv TeX.
Some items may contain deliberate errors. Formatting is uniform; do not infer anything from layout.

## Item 1 — `inI`

Printed source: [GGV5] §2, the interval I = ](1,-1),(1,0)] of directions

```lean
def inI (p : ℤ × ℤ) : Prop := p.2 ≤ 0 ∧ 0 < p.1 ∧ p.1 + p.2 > 0
```

## Item 2 — `dlt`

Printed source: [GGV1] Def. of the counterclockwise order on intervals of directions (1401.1784 TeX ~l.360)

```lean
def dlt (u v : ℤ × ℤ) : Prop := 0 < u.1 * v.2 - u.2 * v.1
```

## Item 3 — `Ed.Mu3`

Printed source: [GGV5] Def "valid edges" condition (3) (1708.07936 TeX §2.1, after l.409)

```lean
def Mu3 (e : Ed) (μ : ℤ) : Prop :=
  1 ≤ μ ∧ μ * e.bb ≤ e.l * (e.b * e.l - e.a) * e.bb + 1 ∧ ¬ (e.d ∣ μ) ∧ (e.l = 1 → μ < e.d) ∧
    1 ≤ μ * e.ab ∧ 1 ≤ μ * e.bb ∧ μ * (e.ρ * e.ab + e.σ * e.l * e.bb) = e.l * (e.ρ + e.σ)
```

## Item 4 — `Ed.Valid`

Printed source: [GGV5] Def "valid edges" (1)-(4)

```lean
def Valid (PL : ℤ → ℤ → Prop) (e : Ed) : Prop :=
  1 ≤ e.l ∧ 1 ≤ e.a ∧ 0 ≤ e.b ∧ 1 ≤ e.a' ∧ 0 ≤ e.b' ∧ (e.a ≠ e.a' ∨ e.b ≠ e.b') ∧
  inI e.dir ∧
  e.a' ≠ e.l * e.b' ∧ e.a < e.l * e.b ∧ e.a - e.l * e.b < e.a' - e.l * e.b' ∧
  (∃ μ, e.Mu3 μ) ∧
  (e.l = 1 → e.a' > e.b' → PL e.a' e.b')
```

## Item 5 — `Ed.Simple`

Printed source: [GGV5] Def "valid edges", last sentence (simple edges)

```lean
def Simple (e : Ed) : Prop :=
  ∃ μ, e.Mu3 μ ∧ μ * e.bb - 1 = e.gap ∧ (e.gap > 1 ∨ e.b' > 0)
```

## Item 6 — `Ed.gmax`

Printed source: [GGV5] definition of gamma_max (§2.2 "The children of a valid edge", l.601ff)

```lean
def gmax (e : Ed) : ℤ := min ((e.b - e.b') / e.gap) (e.b - 1)
/-- `a₁ = a l₁/l + (γ−b)(−σ l₁/ρ)` (both divisions exact since `l ∣ l₁`, `ρ ∣ l₁`). -/
def aγ (e : Ed) (γ : ℤ) : ℤ := e.a * (e.l1 / e.l) + (e.b - γ) * e.σ * (e.l1 / e.ρ)
```

## Item 7 — `Ed.AdmG`

Printed source: [GGV5] Def "admisible" (§2.2)

```lean
def AdmG (e : Ed) (γ : ℤ) : Prop :=
  e.aγ γ < e.l1 * γ ∧ (e.l1 * γ - e.aγ γ > γ ∨ Int.gcd (e.aγ γ) γ > 1)
```

## Item 8 — `Ed.Gen`

Printed source: [GGV5] Def "generated" (§2.2)

```lean
def Gen (e : Ed) (A1 : Cn) : Prop :=
  1 ≤ A1.a ∧ 1 ≤ A1.b ∧
  ((A1 = ⟨e.a', e.l, e.b'⟩ ∧ e.a' < e.l * e.b') ∨
   (e.a' > e.l * e.b' ∧ ∃ γ, e.InGamma γ ∧ e.AdmG γ ∧ A1 = ⟨e.aγ γ, e.l1, γ⟩))
```

## Item 9 — `Final`

Printed source: [GGV5] Def "final corner"

```lean
def Final (A : Cn) : Prop := 1 ≤ A.b ∧ A.l * A.b - A.a ≥ A.b
```

## Item 10 — `Child`

Printed source: [GGV5] Def "child" (§2.3, l.865ff)

```lean
def Child (PL : ℤ → ℤ → Prop) (e e1 : Ed) : Prop :=
  e1.Valid PL ∧ dlt e1.dir e.dir ∧ e.Gen ⟨e1.a, e1.l, e1.b⟩
```

## Item 11 — `Complete`

Printed source: [GGV5] Def "complete chain" (§2.3)

```lean
def Complete (PL : ℤ → ℤ → Prop) (c : Ch) : Prop :=
  (∀ e ∈ c.es, e.Valid PL) ∧ Final c.fin ∧ Chained PL c.es c.fin ∧
  ∃ e0, c.es.head? = some e0 ∧ e0.l = 1
```

## Item 12 — `Adm`

Printed source: [GGV5] Def "cond div" (TeX l.1287)

```lean
def Adm (c : Ch) : Prop :=
  ∀ h < c.es.length, ∀ i < c.es.length, h < i →
    (c.es.getD i dflt).q ∣ Dhi c h i ∧ ¬ ((c.es.getD h dflt).q ∣ (c.es.getD i dflt).q) ∧
    i - h ≤ (Dhi c h i).natAbs.primeFactors.card
```

## Item 13 — `MNk`

Printed source: [GGV5] Def "mn families" (TeX l.1500)

```lean
def MNk (F : Cn) (k m n : ℤ) : Prop :=
  1 ≤ k ∧ k * F.b ≤ F.l * F.b - F.a ∧
  Int.gcd F.b ((F.b * F.l - F.a) / (Int.gcd k (F.b * F.l - F.a) : ℤ)) = 1 ∧
  1 < m ∧ 1 < n ∧ Int.gcd m n = 1 ∧ (m + n) * F.b * k - n * (F.b * F.l - F.a) = k
```

## Item 14 — `P6 (rows 23-34)`

Printed source: [GGV5] §6 tables (TeX ll.1844-1871): length-2 and length-3 chains

```lean
-- length 2 (TeX ll.1844–1860)
    ([(8,1,32), (8,1,28), (11,4,7)], 3, 2, 120),
    ([(8,1,40), (8,1,28), (11,4,7)], 3, 2, 144),
    ([(9,1,27), (9,1,24), (11,3,8)], 2, 3, 108),
    ([(9,1,36), (9,1,24), (11,3,8)], 2, 3, 135),
    ([(10,1,40), (16,5,6), (23,10,3)], 3, 2, 150),
    ([(10,1,40), (18,5,8), (8,5,3)], 3, 2, 150),
    ([(12,1,30), (16,3,10), (11,6,3)], 3, 2, 126),
    ([(12,1,36), (12,1,33), (11,3,8)], 2, 3, 144),
    ([(12,1,36), (9,1,24), (11,3,8)], 2, 3, 144),
    ([(12,1,36), (21,4,9), (19,4,8)], 2, 3, 144),
    ([(12,1,36), (21,4,9), (13,4,5)], 2, 3, 144),
-- length 3 (TeX ll.1865–1871)
    ([(12,1,36), (12,1,30), (16,3,10), (11,6,3)], 3, 2, 144) ]
```

## Item 15 — `P6 (rows 14-22)`

Printed source: [GGV5] §6 table (TeX ll.1824-1838): length-1 chains

```lean
-- length 1 (TeX ll.1824–1838)
    ([(7,1,35), (19,7,5)], 2, 3, 126),
    ([(7,1,42), (13,7,6)], 3, 2, 147),
    ([(7,1,42), (13,7,6)], 2, 3, 147),
    ([(8,1,28), (7,4,3)], 3, 4, 144),
    ([(8,1,28), (11,4,7)], 3, 2, 108),
    ([(9,1,36), (17,9,4)], 3, 2, 135),
    ([(9,1,36), (17,9,4)], 2, 3, 135),
    ([(11,1,33), (19,4,8)], 2, 3, 132),
    ([(12,1,33), (11,3,8)], 2, 3, 135),
```

## Item 16 — `pllcStep`

Printed source: [GGV5] Algorithm "GetPossibleLastLowerCorners" (§1)

```lean
def pllcStep (pfl : List (ℤ × ℤ × (ℤ × ℤ))) (a b : ℤ) : List (ℤ × ℤ × (ℤ × ℤ)) :=
  if b = 0 then pfl ++ [(a, 0, (0, -1))]
  else if a > 2 * b then pfl ++ [(a, b, (1, -2))]
  else
    let best := pfl.foldl (fun cur x =>
      let r := x.1; let s := x.2.1; let d := x.2.2
      if r < a ∧ s < b ∧ r - s < a - b then
        let N1 : ℤ := (Int.gcd (a - r) (b - s) : ℤ)
        let N2 : ℤ := (Int.gcd r s : ℤ)
        let ρ := (b - s) / N1
        let σ := (r - a) / N1
        let g : ℤ := (Int.gcd (ρ + σ) (ρ * a + σ * b) : ℤ)
        let θ := (ρ * a + σ * b) / g
        if dlt d (ρ, σ) ∧ dlt (ρ, σ) cur ∧ ρ < ρ * a + σ * b ∧ (θ ≤ N1 ∨ θ ∣ N2) then (ρ, σ)
        else cur
      else cur) ((1, -1) : ℤ × ℤ)
    if dlt best (1, -1) then pfl ++ [(a, b, best)] else pfl
```
