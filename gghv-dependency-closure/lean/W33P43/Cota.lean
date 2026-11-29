/-
W33-P43 item 2 — a CORRECTED [GGV2] Lemma "para la cota" and Prop "cota", in the kernel.
FRESH CODE (own namespace `W33P43`; no repo code and no Cureton code copied).

Source (read-only text): [GGV2] = Guccione–Guccione–Horruitiner–Valqui, arXiv:1605.09430, TeX
`guccione-papers/tex/1605.09430/main.tex`:
* Def "cadena admisible" l.854 (C₀ = (l,0); C_{j-1} = st(R_j), C_j = en(R_j));
* Remark "los B_is crecen" l.904 (a_j, b_j, a_j − b_j increase along a chain);
* Prop "finitas direcciones" l.720, cases (2)/(3) with ℓ = 1 (ϑ, t' ∈ ℕ, 0 < t' < ϑ,
  ϑ ≤ N₁ resp. ϑ ∣ N₂);
* Lemma "para la cota" l.943, proof ll.945–986 (eq. "auxiliar" l.947, eq. "paquito");
* Prop "cota" l.989, proof l.992.

What was false, and what is corrected.  The 2026-11-07 GGHV-closure leg 1
(`tooling/phase4_campaign/leg1_para_la_cota/leg1_report.md` §3) showed that the Lean PINNING of
"para la cota" used st/en in the REVERSE orientation (Lean's `stFace` maximised v_{1,-1}), so the
pinned statement asked for the transfer en → st, which the paper never proves and which is false
(abstract counterexample (25,20) → (55,45)).  Here:
* `reversed_false` (kernel): the reverse-orientation transfer is FALSE, on exactly that data,
  in our own encoding;
* `para_la_cota_core` / `para_la_cota` (kernel): the paper's orientation st → en, with the step data
  of Prop "finitas direcciones" (2)/(3) as hypotheses — TRUE;
* `cota_abs` (kernel): Prop "cota" for `PLabs`, the endpoints of abstract admissible chains whose
  steps carry that data.  So `W32P43.Cota PLabs` is a THEOREM.
The residual content (NOT proved here, reading B) is the per-step data itself: that a step
st(R) → en(R) of a genuine [GGV2] admissible chain with v_{1,-2}(en) ≤ 0 satisfies `FinStep`
(= Prop "finitas direcciones" (2)/(3) + the "(ρ,σ) = −dir(t' st + ϑ(1,1))" ⇒ eq. "paquito" step).
-/
import W32P43.Corner

set_option autoImplicit false

namespace W33P43
open W31P43 W32P43

/-! ### the arithmetic core of Lemma "para la cota" (st → en orientation) -/

/-- **Core of [GGV2] Lemma "para la cota"** (orientation st → en, eq. "paquito" form).
`(α,β) = st`, `(α',β') = (α,β) + ζ((α,β) + θ(1,1)) = en`, `θ = ϑ/t'`; the only input from
Prop "finitas direcciones" is `θ ≤ (α−β)·ζ(α−β)`, which both cases (2) and (3) give. -/
theorem para_la_cota_core (α β : ℤ) (ζ θ : ℚ) (hb0 : 0 ≤ β) (hβα : β < α)
    (hb : β ≤ (α - β - 1) ^ 2) (hζ : 0 ≤ ζ)
    (hθ : θ ≤ ((α : ℚ) - β) * (ζ * ((α : ℚ) - β))) :
    (β : ℚ) + ζ * (β + θ) < α + ζ * (α + θ) ∧
      (β : ℚ) + ζ * (β + θ) ≤ ((α + ζ * (α + θ)) - (β + ζ * (β + θ)) - 1) ^ 2 := by
  have hD : (1 : ℚ) ≤ (α : ℚ) - β := by
    have : (1 : ℤ) ≤ α - β := by omega
    exact_mod_cast this
  have hbq : (β : ℚ) ≤ ((α : ℚ) - β - 1) ^ 2 := by exact_mod_cast hb
  have hb0q : (0 : ℚ) ≤ β := by exact_mod_cast hb0
  set D : ℚ := (α : ℚ) - β with hDdef
  have hs : 0 ≤ ζ * D := mul_nonneg hζ (by linarith)
  constructor
  · nlinarith
  · -- eq. "auxiliar": β ≤ 2 D (D − 1)  (in fact β ≤ (D−1)² ≤ D(D−1))
    have haux : (β : ℚ) ≤ 2 * D * (D - 1) := by nlinarith
    have h1 : (β : ℚ) + θ ≤ D * (ζ * D + 2 * (D - 1)) := by nlinarith
    have h2 : ζ * ((β : ℚ) + θ) ≤ ζ * (D * (ζ * D + 2 * (D - 1))) :=
      mul_le_mul_of_nonneg_left h1 hζ
    have hex : ((α : ℚ) + ζ * (α + θ)) - (β + ζ * (β + θ)) - 1 = ζ * D + D - 1 := by
      rw [hDdef]; ring
    rw [hex]
    nlinarith

/-- **Prop "finitas direcciones" (2)/(3) step data, ℓ = 1, eq. "paquito" form** (our encoding;
reading B): `(α',β') = (α,β) + ζ((α,β) + (ϑ/t')(1,1))`, `ζ > 0`, `0 < t' < ϑ`, and
case (2) `ϑ ≤ N₁ = gcd(α'−α, β'−β)` or case (3) `ϑ ∣ N₂ = gcd(α,β)`. -/
def FinStep (α β α' β' : ℤ) : Prop :=
  ∃ (ζ : ℚ) (ϑ t' : ℕ), 0 < ζ ∧ 0 < t' ∧ t' < ϑ ∧
    (α' : ℚ) = α + ζ * (α + (ϑ : ℚ) / t') ∧ (β' : ℚ) = β + ζ * (β + (ϑ : ℚ) / t') ∧
    (ϑ ≤ Int.gcd (α' - α) (β' - β) ∨ ϑ ∣ Int.gcd α β)

/-- **[GGV2] Lemma "para la cota"** (st → en), with Prop "finitas direcciones" step data:
both case (2) and case (3) are handled exactly as in the printed proof (ll.951–986). -/
theorem para_la_cota {α β α' β' : ℤ} (hb0 : 0 ≤ β) (hβα : β < α) (hb : β ≤ (α - β - 1) ^ 2)
    (h : FinStep α β α' β') : β' < α' ∧ β' ≤ (α' - β' - 1) ^ 2 := by
  obtain ⟨ζ, ϑ, t', hζ, ht0, htϑ, ha, hb', hcase⟩ := h
  have hD : (1 : ℤ) ≤ α - β := by omega
  have hDq : (1 : ℚ) ≤ (α : ℚ) - β := by exact_mod_cast hD
  have ht0q : (0 : ℚ) < t' := by exact_mod_cast ht0
  have hθϑ : (ϑ : ℚ) / t' ≤ ϑ := by
    rw [div_le_iff₀ ht0q]
    have : (1 : ℚ) ≤ t' := by exact_mod_cast ht0
    nlinarith [(Nat.cast_nonneg ϑ : (0 : ℚ) ≤ ϑ)]
  -- `ζ(α−β) = (α'−α) − (β'−β)` is a positive integer
  have hsz : ζ * ((α : ℚ) - β) = ((α' - α - (β' - β) : ℤ) : ℚ) := by
    push_cast; rw [ha, hb']; ring
  have hspos : (0 : ℚ) < ζ * ((α : ℚ) - β) := mul_pos hζ (by linarith)
  have hsint : (1 : ℤ) ≤ α' - α - (β' - β) := by
    have : (0 : ℚ) < ((α' - α - (β' - β) : ℤ) : ℚ) := hsz ▸ hspos
    have : (0 : ℤ) < α' - α - (β' - β) := by exact_mod_cast this
    omega
  have hs1 : (1 : ℚ) ≤ ζ * ((α : ℚ) - β) := by rw [hsz]; exact_mod_cast hsint
  have hθ : (ϑ : ℚ) / t' ≤ ((α : ℚ) - β) * (ζ * ((α : ℚ) - β)) := by
    rcases hcase with h2 | h3
    · -- case (2): ϑ ≤ N₁ ∣ v_{1,-1}(α'−α, β'−β) = ζ(α−β)
      have hdvd : (Int.gcd (α' - α) (β' - β) : ℤ) ∣ (α' - α - (β' - β)) :=
        dvd_sub (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
      have hle : (Int.gcd (α' - α) (β' - β) : ℤ) ≤ α' - α - (β' - β) :=
        Int.le_of_dvd (by omega) hdvd
      have hϑ : (ϑ : ℤ) ≤ α' - α - (β' - β) := by
        have : (ϑ : ℤ) ≤ (Int.gcd (α' - α) (β' - β) : ℤ) := by exact_mod_cast h2
        omega
      have hϑq : (ϑ : ℚ) ≤ ζ * ((α : ℚ) - β) := by rw [hsz]; exact_mod_cast hϑ
      nlinarith
    · -- case (3): ϑ ∣ N₂ ≤ α − β ≤ (α−β)·ζ(α−β)
      have hN2pos : 0 < Int.gcd α β := Int.gcd_pos_of_ne_zero_left _ (by omega)
      have hϑN : ϑ ≤ Int.gcd α β := Nat.le_of_dvd hN2pos h3
      have hdvd : (Int.gcd α β : ℤ) ∣ (α - β) := dvd_sub (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
      have hle : (Int.gcd α β : ℤ) ≤ α - β := Int.le_of_dvd (by omega) hdvd
      have hϑ : (ϑ : ℤ) ≤ α - β := by
        have : (ϑ : ℤ) ≤ (Int.gcd α β : ℤ) := by exact_mod_cast hϑN
        omega
      have hϑq : (ϑ : ℚ) ≤ (α : ℚ) - β := by exact_mod_cast hϑ
      nlinarith
  obtain ⟨c1, c2⟩ := para_la_cota_core α β ζ ((ϑ : ℚ) / t') hb0 hβα hb hζ.le hθ
  rw [← ha, ← hb'] at c1 c2
  constructor
  · exact_mod_cast c1
  · exact_mod_cast c2

/-- **The literal (reverse-orientation, as pinned 2026-11-07) transfer is FALSE**: there is a
`FinStep` from st = (25,20) to en = (55,45) with the bound at en (45 ≤ 9²) and NOT at st
(20 > 4²).  (The 2026-11-07 leg-1 abstract counterexample, re-derived in our encoding.) -/
theorem reversed_false :
    ¬ ∀ α β α' β' : ℤ, FinStep α β α' β' → 0 ≤ β' → β' < α' → β' ≤ (α' - β' - 1) ^ 2 →
      β < α ∧ β ≤ (α - β - 1) ^ 2 := by
  intro h
  have hs : FinStep 25 20 55 45 := ⟨1, 5, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Or.inl (by decide)⟩
  have := (h 25 20 55 45 hs (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at this

/-! ### abstract admissible chains and Prop "cota" -/

/-- one step of an abstract admissible chain: the new point is in ℕ₀², and if
`v_{1,-2}(en) ≤ 0` the step carries the Prop "finitas direcciones" (2)/(3) data (in the case
`v_{1,-2}(en) > 0` the printed proof of Prop "cota" uses nothing about the step). -/
def AbsStep (α β α' β' : ℤ) : Prop :=
  0 ≤ α' ∧ 0 ≤ β' ∧ (α' - 2 * β' ≤ 0 → FinStep α β α' β')

/-- end points of abstract admissible chains starting at `C₀ = (l,0)`, `l ≥ 1` -/
inductive Reach : ℤ → ℤ → Prop
  | base (l : ℤ) (hl : 1 ≤ l) : Reach l 0
  | step {α β α' β' : ℤ} : Reach α β → AbsStep α β α' β' → Reach α' β'

/-- the abstract "possible last lower corner" predicate -/
def PLabs (a b : ℤ) : Prop := Reach a b

theorem reach_inv {a b : ℤ} (h : Reach a b) : 0 ≤ b ∧ b < a ∧ b ≤ (a - b - 1) ^ 2 := by
  induction h with
  | base l hl => exact ⟨le_rfl, by omega, by positivity⟩
  | @step α β α' β' _ hs ih =>
    obtain ⟨ha0, hb0, hfin⟩ := hs
    by_cases h12 : α' - 2 * β' ≤ 0
    · obtain ⟨c1, c2⟩ := para_la_cota ih.1 ih.2.1 ih.2.2 (hfin h12)
      exact ⟨hb0, c1, c2⟩
    · -- v_{1,-2}(a,b) > 0: b < a − b, so b ≤ a − b − 1 ≤ (a − b − 1)²
      refine ⟨hb0, by omega, ?_⟩
      have hx : 0 ≤ α' - β' - 1 := by omega
      nlinarith

/-- **[GGV2] Prop "cota" for `PLabs` (kernel)**: `W32P43.Cota PLabs` is a theorem. -/
theorem cota_abs : Cota PLabs := fun _ _ h => (reach_inv h).2

/-- non-vacuity: `(7,4)` (Remark "caso 2", n = 2: equality `b = (a−b−1)²`) is in `PLabs`,
through one `FinStep` from `(1,0)` (ζ = 2, ϑ/t' = 2/1, case (2): 2 ≤ gcd(6,4)). -/
theorem plabs_7_4 : PLabs 7 4 :=
  Reach.step (Reach.base 1 le_rfl) ⟨by norm_num, by norm_num, fun _ =>
    ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      Or.inl (by decide)⟩⟩

/-- non-vacuity of the `v_{1,-2} > 0` branch: `(3,1)` is in `PLabs` (step from `(1,0)`). -/
theorem plabs_3_1 : PLabs 3 1 :=
  Reach.step (Reach.base 1 le_rfl) ⟨by norm_num, by norm_num, fun h => by norm_num at h⟩

/-- `(2,1)` is NOT in `PLabs` (it violates the cota bound `1 ≤ 0²`). -/
theorem not_plabs_2_1 : ¬ PLabs 2 1 := fun h => by
  have := (reach_inv h).2.2; norm_num at this

/-! ### C* and the ≤150 list without `Cota`, `CstarLink`, `PLLCAlgComplete` -/

/-- C* is excluded for `PL = PLabs`, with NO named premise -/
theorem cst_excluded_abs : ¬ Complete PLabs cst := cst_excluded_by_cota cota_abs

/-- `Valid` is monotone in the condition-(4) predicate -/
theorem valid_mono {PL PL' : ℤ → ℤ → Prop} (hm : ∀ a b, PL a b → PL' a b) {e : Ed}
    (h : e.Valid PL) : e.Valid PL' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun hl hab => hm _ _ (h12 hl hab)⟩

theorem chained_mono {PL PL' : ℤ → ℤ → Prop} (hm : ∀ a b, PL a b → PL' a b) :
    ∀ (es : List Ed) (F : Cn), Chained PL es F → Chained PL' es F
  | [], _, h => h.elim
  | [_], _, h => h
  | _ :: e1 :: rest, F, h =>
    ⟨⟨valid_mono hm h.1.1, h.1.2.1, h.1.2.2⟩, chained_mono hm (e1 :: rest) F h.2⟩

/-- `Complete` is monotone in the condition-(4) predicate -/
theorem complete_mono {PL PL' : ℤ → ℤ → Prop} (hm : ∀ a b, PL a b → PL' a b) {c : Ch}
    (h : Complete PL c) : Complete PL' c :=
  ⟨fun e he => valid_mono hm (h.1 e he), chained_mono hm _ _ h.2.1, h.2.2.1, h.2.2.2⟩

/-- `GenCore` is monotone in the condition-(4) predicate: GEN for the paper's PLLC predicate gives
GEN for `PLabs` as soon as every paper-PLLC point is in `PLabs` (= residual `FinStep` reading). -/
theorem genCore_mono {K : Type*} [Field K] {PL PL' : ℤ → ℤ → Prop}
    (hm : ∀ a b, PL a b → PL' a b) (h : GenCore K PL) : GenCore K PL' := by
  intro P Q hPQ
  obtain ⟨c, k, m, n, hc, ha, hmn, hd⟩ := h P Q hPQ
  exact ⟨c, k, m, n, complete_mono hm hc, ha, hmn, hd⟩

/-- **HEADLINE (≤150, kernel).** Over any field `K`: under the SINGLE named premise
`GenCore K PLabs` (GEN with condition (4) read as "A' is the end point of an abstract admissible
chain"), every counterexample `(P,Q)` to JC(2) has `max(deg P, deg Q) > 150`, or it has an
admissible complete chain whose corner-sequence key is one of the 34 printed [GGV5] §6 rows.
No `CstarLink`, no `Cota`, no `PLLCAlgComplete`, no `EdgeHasRoot`, no `RamBound`, no
characteristic hypothesis. -/
theorem prop43_le150 {K : Type*} [Field K] (hG : GenCore K PLabs)
    {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey := by
  obtain ⟨c, k, m, n, hc, ha, hmn, hd⟩ := hG P Q hPQ
  by_cases h150 : 150 < max P.totalDegree Q.totalDegree
  · exact Or.inl h150
  · right
    exact ⟨c, k, m, n, hc, hmn, hd,
      gghv_le150_of_not21 PLabs not_plabs_2_1 c hc ha hmn (by omega)⟩

/-- the same from `GenCoreLL K PLabs` (the corner-chain form) -/
theorem prop43_le150_LL {K : Type*} [Field K] (hG : GenCoreLL K PLabs)
    {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey :=
  prop43_le150 (genCore_of_LL hG) hPQ

/-- for ANY predicate `PL ⊆ PLabs` (e.g. the paper's PLLC, once the `FinStep` reading is
discharged) the same conclusion holds under `GenCore K PL`. -/
theorem prop43_le150_of_sub {K : Type*} [Field K] {PL : ℤ → ℤ → Prop}
    (hsub : ∀ a b, PL a b → PLabs a b) (hG : GenCore K PL)
    {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey :=
  prop43_le150 (genCore_mono hsub hG) hPQ

/-- non-vacuity of the C*-exclusion's dependence on the bound: for the unrestricted predicate
(`PL = True`, condition (4) deleted) the C* chain IS complete (so `prop43_le150`'s proof genuinely
uses `PLabs`). -/
theorem cst_complete_True : Complete (fun _ _ => True) cst := (cst_ok _ trivial).1

/-! ### controls: the `FinStep` premise is load-bearing; `CstarLink` for `PLabs` -/

/-- abstract chains WITHOUT the Prop "finitas direcciones" step data (Lemma premise dropped) -/
inductive ReachW : ℤ → ℤ → Prop
  | base (l : ℤ) (hl : 1 ≤ l) : ReachW l 0
  | step {α β α' β' : ℤ} : ReachW α β → 0 ≤ α' → 0 ≤ β' → ReachW α' β'

theorem reachW_2_1 : ReachW 2 1 := ReachW.step (ReachW.base 1 le_rfl) (by norm_num) (by norm_num)

/-- dropping `FinStep` breaks Prop "cota": `(2,1)` becomes reachable and violates the bound -/
theorem not_cota_reachW : ¬ Cota ReachW := fun h => by
  have := (h 2 1 reachW_2_1).2; norm_num at this

/-- the C* key is not among the 34 printed keys -/
theorem cstarN_not_printed : CstarN ∉ P6n := by decide +kernel

/-- **`CstarLink K PLabs` holds — VACUOUSLY** (kernel): no `PLabs`-complete admissible chain has the
C* key at all (`gghv_le150_of_not21` + `not_plabs_2_1` + `cstarN_not_printed`).  This discharges
the named premise for `PL = PLabs` but proves NOTHING about the W5-P1b link P-a..P-d; the
certificate `cstarSys_false` is not needed on this route. -/
theorem cstarLink_abs (K : Type*) [Field K] : CstarLink K PLabs := by
  intro P Q _ c k m n hc ha hmn _ hkey
  exfalso
  have h84 : max m n * c.v11 = 84 := by
    have := congrArg (fun r : Key => r.2.2.2) hkey
    simpa [keyOf, normKey, CstarKey] using this
  have hmem : keyOf c m n ∈ P6.map normKey :=
    gghv_le150_of_not21 PLabs not_plabs_2_1 c hc ha hmn (by omega)
  rw [hkey, P6n_eq, CstarN_eq] at hmem
  exact cstarN_not_printed hmem

/-- W32-P43's `ce_deg_gt150_or_printed` (the CstarLink route) instantiated at `PL = PLabs`:
its `CstarLink` premise is now discharged (vacuously), leaving `GenCore K PLabs` and char 0. -/
theorem ce_le150_cstarRoute {K : Type*} [Field K] [CharZero K] (hG : GenCore K PLabs)
    {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey :=
  ce_deg_gt150_or_printed hG (cstarLink_abs K) hPQ

/-- ℕ `decide` twin of plant PQ (true value): the cota bound at en = (55,45) -/
theorem tq : (45 : ℕ) ≤ (55 - 45 - 1) ^ 2 := by decide

end W33P43
