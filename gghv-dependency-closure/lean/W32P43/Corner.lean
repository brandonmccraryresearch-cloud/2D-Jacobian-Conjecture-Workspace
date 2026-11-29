/-
W32-P43 items 4–5 — the corner-chain route that discharges condition (4) ([GGV5] Def "valid
edges" (4): `l = 1 ∧ a' > b' → (a',b') ∈ PLLC`).  FRESH CODE.

PROVED (kernel):
* `pllc` : a fresh executable transcription of [GGV5] Algorithm "GetPossibleLastLowerCorners"
  (arXiv:1708.07936 TeX, Algorithm `PLLC`, §1), and `pllc_not_21 : (2,1) ∉ pllc 2`.
* `cst_excluded_by_cota` : if the condition-(4) predicate satisfies [GGV2] Prop "cota"
  (1605.09430 TeX l.989: a possible last lower corner has `b < a` and `b ≤ (a-b-1)²`), the C* chain
  `((7,21),(2,1)) → (12≀4,5)` is not complete — a SECOND, independent route for C*
  (no use of the W5-P1b certificate).
* `genCore_of_LL` : the C*-free GEN splits as "chain with condition (4) deleted" + "every
  `l = 1` edge end `A'` with `a' > b'` satisfies PL" (`GenCoreLL`).
* `ce_deg_gt150_or_printed_cota` : under `GenCoreLL K PL` and `Cota PL` (no `CstarLink`), every
  counterexample has `max deg > 150` or a chain key among the 34 printed [GGV5] §6 rows.

STATED (named premises, NOT proved; readings B):
* `Cota PL` ([GGV2] Prop "cota", l.989; its proof uses Lemma "para la cota" l.943 — the
  GGHV-closure audit of 2026-11-20 found the LITERAL "para la cota" false as pinned, so this premise
  must be re-proved, not cited).
* `PLLCAlgComplete PL xmax` ([GGV5] Algorithm PLLC correctness: Remark 3.19 + Prop "cota" +
  Prop "cotasjacobiano2.12").
* `EdgeHasRoot K` (Puiseux root ↔ corner data, converse of `Newton.hahn_root_isSlope`;
  [GGV2] Prop "Newton Puiseux" l.292).
* `RamBound K` (the ramification bound `n ≤ deg_y`; NOT stated in Phase 1's
  `PuiseuxSeries.exists_root_mem_subfield`, whose statement is only `∃ x ∈ PuiseuxSeries.subfield K`,
  and whose proof multiplies the index by `q = m - i₀ ≤ m` at each descent step, giving only
  `n ≤ m!` if one tracked it).
-/
import W32P43.GenP
import W32P43.Newton

set_option autoImplicit false

namespace W32P43
open W31P43

/-! ### Algorithm PLLC (fresh transcription) -/

/-- one `(a,b)` step of Algorithm PLLC on the list `PFL` of `(a, b, (ρ,σ)_{a,b})` -/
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
        if dlt d (ρ, σ) ∧ dlt (ρ, σ) cur ∧ ρ ≤ ρ * a + σ * b ∧ (θ ≤ N1 ∨ θ ∣ N2) then (ρ, σ)
        else cur
      else cur) ((1, -1) : ℤ × ℤ)
    if dlt best (1, -1) then pfl ++ [(a, b, best)] else pfl

/-- Algorithm PLLC: the list `PFL` for `1 ≤ a ≤ xmax` (`b` runs while `b ≤ (a-b-1)²`, `b < a`,
equivalent to the printed `b ≤ ½(2a - √(4a-3) - 1)` by [GGV5] §1 Remark) -/
def pfl (xmax : ℤ) : List (ℤ × ℤ × (ℤ × ℤ)) :=
  (irange 1 xmax).foldl (fun p a =>
    (irange 0 (a - 1)).foldl (fun q b => if b ≤ (a - b - 1) ^ 2 then pllcStep q a b else q) p) []

/-- the output list `PLLC` -/
def pllc (xmax : ℤ) : List (ℤ × ℤ) := (pfl xmax).map fun x => (x.1, x.2.1)

/-- **[GGV5] TeX l.1818, "(2,1) ∉ PLLC"**, for the transcribed algorithm run up to `x_max = 2`
(the algorithm only appends, so the entries with first coordinate `a` are fixed once step `a` is
done; `x_max = 50` exceeded the kernel's recursion depth — W32-F lesson). -/
theorem pllc_not_21 : (2, 1) ∉ pllc 2 := by decide +kernel

/-- non-vacuity of `pllc`: `(3,1)` (via `a > 2b`) and `(5,2)` are in it, `(7,0)` too -/
theorem pllc_wit : (3, 1) ∈ pllc 3 ∧ (5, 2) ∈ pllc 5 ∧ (7, 0) ∈ pllc 7 := by decide +kernel

/-! ### named premises of the corner-chain route -/

/-- **[GGV2] Prop "cota" (named premise)** for a condition-(4) predicate `PL` (possible last lower
corners): `b < a` and `b ≤ (a-b-1)²` -/
def Cota (PL : ℤ → ℤ → Prop) : Prop := ∀ a b, PL a b → b < a ∧ b ≤ (a - b - 1) ^ 2

/-- **[GGV5] Algorithm PLLC completeness (named premise)** -/
def PLLCAlgComplete (PL : ℤ → ℤ → Prop) : Prop :=
  ∀ a b, 1 ≤ a → PL a b → (a, b) ∈ pllc a

/-- C* is excluded by `Cota` alone (through condition (4) at `A₀' = (2,1)`). -/
theorem cst_excluded_by_cota {PL : ℤ → ℤ → Prop} (h : Cota PL) : ¬ Complete PL cst := by
  intro hc
  have := h 2 1 (cst_needs_PL PL hc)
  norm_num at this

/-- C* is excluded by Algorithm-PLLC completeness alone. -/
theorem cst_excluded_by_pllc {PL : ℤ → ℤ → Prop} (h : PLLCAlgComplete PL) :
    ¬ Complete PL cst :=
  fun hc => pllc_not_21 (h 2 1 (by norm_num) (cst_needs_PL PL hc))

/-- **GenCoreLL (named premise; reading B)**: GEN with condition (4) deleted (`PL = True`), plus the
last-lower-corner link: each `l = 1` edge end `A' = (a',b')` with `a' > b'` satisfies `PL`
([GGV2] Remark "Con Jac falsa starting triple" ← [GGV1] Remark 6.3, Def "llc", Remark
"parte inferior" l.924). -/
def GenCoreLL (K : Type*) [Field K] (PL : ℤ → ℤ → Prop) : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) K, CE K P Q →
    ∃ (c : Ch) (k m n : ℤ), Complete (fun _ _ => True) c ∧ Adm c ∧ MNk c.fin k m n ∧
      (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
      ∀ e ∈ c.es, e.l = 1 → e.a' > e.b' → PL e.a' e.b'

theorem genCore_of_LL {K : Type*} [Field K] {PL : ℤ → ℤ → Prop} (h : GenCoreLL K PL) :
    GenCore K PL := by
  intro P Q hPQ
  obtain ⟨c, k, m, n, ⟨hv, hch, hF, hhd⟩, ha, hmn, hd, hPL⟩ := h P Q hPQ
  refine ⟨c, k, m, n, ⟨fun e he => ?_, ?_, hF, hhd⟩, ha, hmn, hd⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hv e he
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hPL e he⟩
  · -- `Chained` only uses `PL` through `Child`'s `Valid`
    obtain ⟨es, F⟩ := c
    simp only at hch hv hPL ⊢
    clear hhd hF ha hmn hd
    revert hv hch hPL
    induction es with
    | nil => intro _ hch _; exact hch.elim
    | cons e rest ih =>
      intro hv hch hPL
      cases rest with
      | nil => exact hch
      | cons e1 rest' =>
        obtain ⟨⟨hv1, hd1, hg1⟩, hrest⟩ := hch
        refine ⟨⟨?_, hd1, hg1⟩, ih (fun x hx => hv x (by simp_all)) hrest
          (fun x hx => hPL x (by simp_all))⟩
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hv1
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hPL e1 (by simp)⟩

/-- **≤150 via the corner route, no W5-P1b certificate.** Under `GenCoreLL K PL` and `Cota PL`:
every counterexample has `max deg > 150` or a chain key among the 34 printed rows. -/
theorem ce_deg_gt150_or_printed_cota {K : Type*} [Field K] {PL : ℤ → ℤ → Prop}
    (hG : GenCoreLL K PL) (hC : Cota PL) {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PL c ∧ MNk c.fin k m n ∧
        keyOf c m n ∈ P6.map normKey := by
  obtain ⟨c, k, m, n, hc, ha, hmn, hd⟩ := genCore_of_LL hG P Q hPQ
  by_cases h150 : 150 < max P.totalDegree Q.totalDegree
  · exact Or.inl h150
  · right
    have h21 : ¬ PL 2 1 := fun h => by have := hC 2 1 h; norm_num at this
    exact ⟨c, k, m, n, hc, hmn, gghv_le150_of_not21 PL h21 c hc ha hmn (by omega)⟩

/-! ### Puiseux-side named premises -/

open Newton in
/-- **EdgeHasRoot (named premise)**: every slope direction of a monic `f` over `HahnSeries ℚ K` is
the order of a root (converse of `Newton.hahn_root_isSlope`; [GGV2] Prop "Newton Puiseux"). -/
def EdgeHasRoot (K : Type*) [Field K] : Prop :=
  ∀ f : Polynomial (HahnSeries ℚ K), f.Monic → ∀ γ : ℚ,
    IsSlope (npts (HahnSeries.addVal ℚ K) f) γ →
      ∃ z : HahnSeries ℚ K, z ≠ 0 ∧ f.eval z = 0 ∧ z.order = γ

/-- **RamBound (named premise)**: a monic `f` over `HahnSeries ℚ K` with integer-exponent
coefficients (i.e. over `K((x))`) has a root whose exponents lie in `(1/n)ℤ` for some
`1 ≤ n ≤ deg f`. -/
def RamBound (K : Type*) [Field K] : Prop :=
  ∀ f : Polynomial (HahnSeries ℚ K), f.Monic → 1 ≤ f.natDegree →
    (∀ i, ∀ q ∈ (f.coeff i).support, ∃ k : ℤ, q = k) →
      ∃ z : HahnSeries ℚ K, f.eval z = 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ n ≤ f.natDegree ∧
        ∀ q ∈ z.support, ∃ k : ℤ, q = k / n

end W32P43
