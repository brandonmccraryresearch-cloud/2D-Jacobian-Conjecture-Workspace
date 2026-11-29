/-
W32-P43 (Theorem R wave 32) — the printed [GGV5] ≤150 list (arXiv:1708.07936 §6, TeX ll.1792–1871;
family rows take their corners from the §5 family tables, TeX ll.1669–1717) and the corner-sequence
row key.  FRESH CODE; builds on the W31-P43 Phase A definitions (imported, unchanged).

Row key = (corner sequence A₀,…,A_{j+1} as geometric points, m, n, max(m,n)·v₁₁(A₀)).
Each printed corner `p/q` is entered RAW as `(p, q, b)` and normalised by `geo` when compared,
so the transcription is literal (e.g. the printed `(12/4,5)` is `(12,4,5)`).
-/
import W31P43.Gen

set_option autoImplicit false

namespace W32P43
open W31P43

/-- the geometric point `(a/l, b)` of the corner `(a≀l, b)`, as a reduced fraction `(num, den, b)` -/
def geo (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let g : ℤ := (Int.gcd p.1 p.2.1 : ℤ)
  (p.1 / g, p.2.1 / g, p.2.2)

/-- the corner sequence `A₀, A₁, …, A_{j+1}` of a chain, as raw `(a, l, b)` -/
def corners (c : Ch) : List (ℤ × ℤ × ℤ) :=
  c.es.map (fun e => (e.a, e.l, e.b)) ++ [(c.fin.a, c.fin.l, c.fin.b)]

abbrev Key := List (ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ

def normKey (r : Key) : Key := (r.1.map geo, r.2)

/-- every `(m,n) ∈ MN_k(final)` with `max(m,n)·v₁₁ ≤ Dmax` gives a key in `tab` (keys normalised) -/
def keysOK (Dmax : ℤ) (tab : List Key) (c : Ch) : Bool :=
  let F := c.fin
  (irange 1 (F.l * F.b)).all fun k =>
    (irange 2 (Dmax / c.v11)).all fun m =>
      let n := k * (m * F.b - 1) / (F.b * F.l - F.a - F.b * k)
      !(decide (MNk F k m n ∧ max m n * c.v11 ≤ Dmax)) ||
        (tab.map normKey).contains ((corners c).map geo, m, n, max m n * c.v11)

/-- the produced (normalised) keys of a chain -/
def keysOf (Dmax : ℤ) (c : Ch) : List Key :=
  let F := c.fin
  (irange 1 (F.l * F.b)).flatMap fun k =>
    (irange 2 (Dmax / c.v11)).filterMap fun m =>
      let n := k * (m * F.b - 1) / (F.b * F.l - F.a - F.b * k)
      if MNk F k m n ∧ max m n * c.v11 ≤ Dmax then
        some ((corners c).map geo, m, n, max m n * c.v11) else none

/-- the chains with the single starting corner `(a, b)` (level 1), condition (4) given by `PLb` -/
def chainsAB (PLb : ℤ → ℤ → Bool) (a b : ℤ) : List Ch :=
  ((edgesFrom PLb 1 a b).flatMap fun e => chainsFrom PLb (b.toNat + 1) e).filter fun c => decide (AdmW c)

/-- the chains with starting corner `(a, b)`, `lo ≤ b ≤ hi` -/
def chainsAr (PLb : ℤ → ℤ → Bool) (a lo hi : ℤ) : List Ch :=
  (irange lo hi).flatMap fun b => chainsAB PLb a b

/-- [GGV5] §6: the 34 printed possible counterexamples with max deg ≤ 150, RAW transcription.
13 family rows (corners from the §5 family tables) + 9 length-1 + 11 length-2 + 1 length-3. -/
def P6 : List Key :=
  [ -- family rows (TeX ll.1798–1816; corners: F1,F2,F3,F7,F8,F9,F11,F17 ll.1678–1694, F22,F24 ll.1712–1714)
    ([(4,1,12), (7,4,3)], 3, 4, 64),
    ([(4,1,12), (7,4,3)], 5, 7, 112),
    ([(5,1,20), (7,5,2)], 2, 3, 75),
    ([(5,1,20), (7,5,2)], 3, 5, 125),
    ([(5,1,20), (8,5,3)], 3, 2, 75),
    ([(6,1,15), (7,3,4)], 2, 7, 147),
    ([(6,1,15), (8,3,5)], 3, 7, 147),
    ([(7,1,21), (11,7,2)], 2, 3, 84),
    ([(7,1,21), (11,7,2)], 3, 5, 140),
    ([(7,1,21), (13,7,3)], 2, 5, 140),
    ([(9,1,24), (11,3,8)], 2, 3, 99),
    ([(8,1,24), (14,4,6), (5,4,2)], 2, 3, 96),
    ([(8,1,24), (14,4,6), (19,8,3)], 3, 4, 128),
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
    ([(12,1,36), (21,4,9), (12,4,5)], 2, 3, 144),
    -- length 3 (TeX ll.1865–1871)
    ([(12,1,36), (12,1,30), (16,3,10), (11,6,3)], 3, 2, 144) ]

/-- the C* key (Moh's sixth case, [GGV5] TeX l.1818; W5-P1 `CHAIN 7,1,21,2,1,1|12,4,5 MN 1,2,3`):
corners (7,21) → (12≀4,5), (m,n) = (2,3), max deg 84 -/
def CstarKey : Key := ([(7,1,21), (12,4,5)], 2, 3, 84)

/-- the table the condition-(4)-deleted generator is checked against -/
def P6C : List Key := P6 ++ [CstarKey]

/-- the 34 printed keys, normalised (literal; `P6n_eq` checks it against `P6`) -/
def P6n : List Key :=
  [ ([(4, 1, 12), (7, 4, 3)], 3, 4, 64),
    ([(4, 1, 12), (7, 4, 3)], 5, 7, 112),
    ([(5, 1, 20), (7, 5, 2)], 2, 3, 75),
    ([(5, 1, 20), (7, 5, 2)], 3, 5, 125),
    ([(5, 1, 20), (8, 5, 3)], 3, 2, 75),
    ([(6, 1, 15), (7, 3, 4)], 2, 7, 147),
    ([(6, 1, 15), (8, 3, 5)], 3, 7, 147),
    ([(7, 1, 21), (11, 7, 2)], 2, 3, 84),
    ([(7, 1, 21), (11, 7, 2)], 3, 5, 140),
    ([(7, 1, 21), (13, 7, 3)], 2, 5, 140),
    ([(9, 1, 24), (11, 3, 8)], 2, 3, 99),
    ([(8, 1, 24), (7, 2, 6), (5, 4, 2)], 2, 3, 96),
    ([(8, 1, 24), (7, 2, 6), (19, 8, 3)], 3, 4, 128),
    ([(7, 1, 35), (19, 7, 5)], 2, 3, 126),
    ([(7, 1, 42), (13, 7, 6)], 3, 2, 147),
    ([(7, 1, 42), (13, 7, 6)], 2, 3, 147),
    ([(8, 1, 28), (7, 4, 3)], 3, 4, 144),
    ([(8, 1, 28), (11, 4, 7)], 3, 2, 108),
    ([(9, 1, 36), (17, 9, 4)], 3, 2, 135),
    ([(9, 1, 36), (17, 9, 4)], 2, 3, 135),
    ([(11, 1, 33), (19, 4, 8)], 2, 3, 132),
    ([(12, 1, 33), (11, 3, 8)], 2, 3, 135),
    ([(8, 1, 32), (8, 1, 28), (11, 4, 7)], 3, 2, 120),
    ([(8, 1, 40), (8, 1, 28), (11, 4, 7)], 3, 2, 144),
    ([(9, 1, 27), (9, 1, 24), (11, 3, 8)], 2, 3, 108),
    ([(9, 1, 36), (9, 1, 24), (11, 3, 8)], 2, 3, 135),
    ([(10, 1, 40), (16, 5, 6), (23, 10, 3)], 3, 2, 150),
    ([(10, 1, 40), (18, 5, 8), (8, 5, 3)], 3, 2, 150),
    ([(12, 1, 30), (16, 3, 10), (11, 6, 3)], 3, 2, 126),
    ([(12, 1, 36), (12, 1, 33), (11, 3, 8)], 2, 3, 144),
    ([(12, 1, 36), (9, 1, 24), (11, 3, 8)], 2, 3, 144),
    ([(12, 1, 36), (21, 4, 9), (19, 4, 8)], 2, 3, 144),
    ([(12, 1, 36), (21, 4, 9), (3, 1, 5)], 2, 3, 144),
    ([(12, 1, 36), (12, 1, 30), (16, 3, 10), (11, 6, 3)], 3, 2, 144) ]

theorem P6n_eq : P6.map normKey = P6n := by decide +kernel

/-- the normalised C* key -/
def CstarN : Key := ([(7, 1, 21), (3, 1, 5)], 2, 3, 84)

theorem CstarN_eq : normKey CstarKey = CstarN := by decide +kernel

/-- the C* shape of a chain: every edge has `l = 1` and `A' = (2,1)` -/
def cstShape (c : Ch) : Bool := c.es.all fun e => e.l == 1 && e.a' == 2 && e.b' == 1

/-- the strengthened check: every produced key is printed, or it is the C* key AND the chain has
the C* shape (so condition (4) at `A' = (2,1)` is what excludes it) -/
def keysOKs (Dmax : ℤ) (c : Ch) : Bool :=
  let F := c.fin
  (irange 1 (F.l * F.b)).all fun k =>
    (irange 2 (Dmax / c.v11)).all fun m =>
      let n := k * (m * F.b - 1) / (F.b * F.l - F.a - F.b * k)
      !(decide (MNk F k m n ∧ max m n * c.v11 ≤ Dmax)) ||
        (P6n.contains ((corners c).map geo, m, n, max m n * c.v11) ||
          ((((corners c).map geo, m, n, max m n * c.v11) == CstarN) && cstShape c))

/-- the per-chain check used under a first edge (the generator's `AdmW` filter inlined) -/
def chk (Dmax : ℤ) (c : Ch) : Bool := !(decide (AdmW c)) || keysOKs Dmax c

theorem chainsAB_all_of {a b : ℤ} {Dmax : ℤ}
    (h : (edgesFrom tTrue 1 a b).all (fun e => (chainsFrom tTrue (b.toNat + 1) e).all (chk Dmax)) = true) :
    (chainsAB tTrue a b).all (keysOKs Dmax) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  unfold chainsAB at hc
  rw [List.mem_filter, List.mem_flatMap] at hc
  obtain ⟨⟨e, he, hce⟩, hadm⟩ := hc
  have := List.all_eq_true.1 (h e he) c hce
  simpa [chk, hadm] using this

theorem all_of_getD {α : Type} (l : List α) (d : α) (p : α → Bool)
    (h : ∀ i < l.length, p (l.getD i d) = true) : l.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  simpa [List.getD_eq_getElem?_getD, hi] using this

end W32P43
