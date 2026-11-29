# W32-P43 REPORT — GGHV Prop 4.3 / [GGV5] completeness, Puiseux-free first (wave 32)

**CLAIM.** (1) In the Lean kernel: the generator of admissible complete chains with condition (4) deleted (any `PL`), cut at $\max(m,n)\,v_{11}\le150$, produces EXACTLY the 34 printed [GGV5] §6 corner-sequence keys plus one extra, the C* key `((7,21),(12≀4,5)),(2,3),84`, and the extra one only from chains whose every edge has $l=1$, $A'=(2,1)$ (`gghv_le150`, both directions: `printed_all_produced`). (2) C* is then removed three ways, each with its premise NAMED: the W5-P1b certificate via `CstarLink` (`ce_deg_gt150_or_printed`), [GGV2] Prop "cota" via `Cota` (`ce_deg_gt150_or_printed_cota`, `cst_excluded_by_cota`), or Algorithm-PLLC completeness (`cst_excluded_by_pllc`). (3) GEN, the corner-chain lemmas, `EdgeHasRoot` and `RamBound` are stated as named Props; NOT proved. (4) Own-namespace Newton-polygon API with root-order-is-a-slope lemma (kernel). (5) REUSE bridge: Cureton's Puiseux root + our Newton lemma (kernel).

**STATUS.** GGHV Prop 4.3 / [GGV5] completeness: **OPEN — ATTACK CONTINUING.** Kernel results 4K/I1 (same agent). All readings (Lean defs ↔ printed paper; named premises ↔ papers) grade B, unaudited. JC(2) not touched.

| Check | Result |
|---|---|
| Builds (all reported modules + 24 `K/A*` + 9 `K/H*`) | PASS, EXIT=0 |
| `#print axioms` (31 reported/helper names) | PASS: headline theorems EXACT3 `[propext, Classical.choice, Quot.sound]`; helpers strict subsets (`cstarSys_false`, `cst_needs_PL`, `pllc_not_21`, `pllc_wit`, `W5P1b_…` = `[propext, Quot.sound]` or less; `P6n_eq`, `CstarN_eq` none) |
| Forbidden-token scan, reported files | PASS, 0 hits; plants: 3 hits (PA axiom, PS sorry ×2) as expected |
| leanchecker | PASS: 41/41 modules LC_EXIT=0 (8 reported + 24 K/A* + 9 K/H*) |
| Plants | PD, PF, PX, PS, PA, PE CAUGHT; PB/PB2/PB3 NOT ACHIEVED (see §Plants) |

## 1. ≤150 list (A6)

- Source: [GGV5] = arXiv:1708.07936, free TeX (`guccione-papers/tex/1708.07936/main.tex`), §6 tables ll.1824–1871; l.1794 says 34. **Transcribed: 34 rows** (`Tab150.P6`, raw, e.g. printed $(12/4,5)$ kept as `(12,4,5)`; normalised `P6n`, `P6n_eq` by kernel). Count confirmed: the 34 printed keys are pairwise distinct after normalisation.
- Kernel check at M = 50 (`a+b ≤ 50`), bound 150, check `keysOKs 150`: every key is in `P6n`, or equals `CstarN` AND the chain is C*-shaped. Split: per starting corner $(a,b)$ (`K/A1..A24`, theorems `kb_a_b`); the 9 heavy $(a,b)$ — (6,30)(8,32)(8,40)(9,27)(9,36)(10,30)(10,40)(12,30)(12,36) — further split per FIRST EDGE (`K/H a_b`, theorems `ke_a_b_i`, glued by `chainsAB_all_of`, `all_of_getD`, `interval_cases`). Peak private RSS per module ≤ 13.2 GB (A6), (12,36) 3.06 GB / 226 s after the split (it was KILLED at 20 GB twice as one module).
- Assembly: `Final150.gghv_le150` (any `PL`, `Complete PL c`, full `Adm c`, `MNk`, degree ≤ 150 ⇒ key ∈ printed ∨ (key = C* ∧ all edges $l=1, A'=(2,1)$)); `gghv_le150_of_not21` (`¬PL 2 1` ⇒ printed); `gghv_le150_noCstar`.
- Converse `Conv.printed_all_produced`: every one of the 34 printed keys is produced (first-edge index from #eval Diag5, re-checked by kernel). So generator ≡ printed ∪ {C*} exactly at ≤150.
- **How C* enters**: only through the first edge's $A_0'=(2,1)$ — `cst_needs_PL` (kernel): a complete chain on the C* corner data forces `PL 2 1`; `cst_ok`: with `PL 2 1` it IS complete and admissible (non-vacuity). This matches [GGV5] TeX l.1818 (C* = Moh's case, discarded since $(2,1)\notin$ PLLC).
- **C* via W5-P1b**: `Cstar.lean` = verbatim W5-P1b certificate (sha of the original file aa512f90…; namespace `W32P43.W5`, `#print` removed). `GenP.CstarSys K` is the certificate's 41-equation / 62-unknown system, stated as "not every assignment violates it" (classically = solvable). `cstarSys_false : ¬ CstarSys K` (char 0). `CstarLink K PL` (NAMED PREMISE = W5-P1b P-a..P-d: a counterexample whose chain has the C* key yields a solution of `CstarSys K`) — NOT proved, reading B. `ce_deg_gt150_or_printed` (GenCore + CstarLink, char 0): every counterexample has $\max\deg>150$ or a printed key. `ce_deg_gt150_or_printed_or_cstar` (GenCore only): the C* key is the only extra.

## 2. GEN (named Prop)

`GenP.GenCore K PL`: every counterexample $(P,Q)$ (Keller, not an automorphism; `Keller`, `IsAuto`, `CE` over `MvPolynomial (Fin 2) K`) has an admissible complete chain `c`, a `k`, and $(m,n)\in MN_k$ with $\max(\deg P,\deg Q)=\max(m,n)\,v_{11}$. Rests on (docstring lists the line refs): [GGV1] §4–§5 (corner theory of Jacobian pairs in $L^{(l)}$, regular corners, the reduction to a "standard $(m,n)$-pair"), [GGV5] §2–§5 (valid edges, children, complete chains, Def "cond div", MN families), [GGV2] Props puiseux/Newton Puiseux (ll.280, 292). Proved pieces: `jac_swap`, `keller_swap`, `id_keller_auto` (non-vacuity), `genCore_of_LL` (GenCore follows from `GenCoreLL` = chain with condition (4) deleted + "every $l=1$ edge end with $a'>b'$ satisfies PL"). GEN itself: **OPEN — ATTACK CONTINUING** (reading B).

## 3. B1 Newton API (OWN code, `W32P43.Newton`, no Cureton code)

`lin`, `face`, `IsSlope` (face has ≥2 points), `cands`, `slopes`, `mem_face`, `tie_of_mem_face`, `eq_of_mem_face`, `mem_slopes`, `isSlope_iff`; `root_two_min` (for any `AddValuation`, a nonzero root forces the minimum of $v(a_i)+i\,v(z)$ to be attained twice); `npts`, `root_isSlope`; `hahn_root_isSlope` (over `HahnSeries ℚ K`: a nonzero root's `order` is a slope of the Newton points); `nptsPS`, `edgePoly` (defs, over `PowerSeries K`); witness `witness_y2_x : slopes {(0,1),(2,0)} = {1/2}`. All EXACT3, kernel.

## 4. Ramification bound

Read Phase 1 `PuiseuxSeries.exists_root_mem_subfield` (AlgClosed.lean l.347) as text: the statement is only $\exists x\in$ `PuiseuxSeries.subfield K`, root. **No ramification bound is stated.** Its proof (`_aux`, l.311, strong induction on degree; each `newton_puiseux_descent` step re-enters at index $n\cdot q$, $q=m-i_0\le m$) gives at best $n\le m!$ if tracked (my hand reading, unverified). Decision: `Corner.RamBound K` stated as a NAMED PREMISE ($\exists$ root with exponents in $\frac1n\mathbb Z$, $1\le n\le\deg$). Not proved: **OPEN — ATTACK CONTINUING.**

## 5. Corner-chain Props (statements; `Corner.lean`)

- `pllc` — fresh executable transcription of [GGV5] Algorithm "GetPossibleLastLowerCorners"; `pllc_not_21 : (2,1) ∉ pllc 2`, `pllc_wit` (non-vacuity: (3,1),(5,2),(7,0)). Deviation: run to `x_max = a` (algorithm is append-only, so entries with first coordinate $a$ are final after step $a$); `x_max = 50` hit kernel deep recursion.
- `Cota PL` ([GGV2] Prop cota l.989: $b<a$, $b\le(a-b-1)^2$) — named premise. NOTE: the 2026-11-20 audit found the literal Lemma "para la cota" false as pinned; this premise must be re-proved, not cited.
- `PLLCAlgComplete PL` (Algorithm PLLC correctness) — named premise.
- `GenCoreLL K PL` (regular corner → valid edge + last lower corner → PL, i.e. [GGV2] Remark "Con Jac falsa starting triple" l.933 / Def llc l.927) — named premise.
- `EdgeHasRoot K` (Puiseux root ↔ corner data: every slope of a monic $f$ over Hahn series is the order of a root; converse of `hahn_root_isSlope`; [GGV2] Prop Newton Puiseux l.292) — named premise.
- `RamBound K` — named premise (§4).
- Proved: `cst_excluded_by_cota`, `cst_excluded_by_pllc`, `genCore_of_LL`, `ce_deg_gt150_or_printed_cota` (GenCoreLL + Cota ⇒ >150 or printed; no W5-P1b).
- **Size estimate (honest, a guess, not a measurement):** `EdgeHasRoot` from Phase 1 + our API ≈ 0.5–1.5k lines. `RamBound` by re-running the descent with an index counter ≈ 1–2k. `Cota`/`PLLCAlgComplete` ([GGV2] §3, needs the corrected "para la cota") ≈ 3–6k. `GenCoreLL`/GenCore ([GGV1] §4–§5 corner theory over $L^{(l)}$ + [GGV5] §2–§5 reduction, the real bulk) ≈ 10–25k lines. Total ≈ 15–35k lines Lean, many weeks of agent time; the ≤150 finite part is done.

## 6. Outside-audit packet (FROZEN, NOT SENT)

`audit/PACKET.md` (16 items: Lean def ↔ printed source), `audit/ANSWER_KEY.json` (sealed: 4 planted truth-changing mismatches — `MNk` `<`→`≤`, `Final` `>`→`≥`, a P6 row $(12/4,5)\to(13/4,5)$, `pllcStep` `≤`→`<`; 2 harmless decoys), `audit/gen_packet.py`, `audit/README.md` (unsent; verifier choice is Brandon's call; scoring rule fixed). Seals (`audit/SEALS.sha256`, recorded 02:56:02Z, before the README): PACKET 5fb84a54…6327, KEY 5b773da3…d912, generator d7ebfb4a…3ae0, README 03f29842…ee1a.

## 7. REUSE vs OWN tracks (Brandon 2026-11-28 21:00 CST)

| Theorem | Rests on Cureton code? | Rests on our own code |
|---|---|---|
| `Bridge.cureton_root_slope` | YES (imports vendored Puiseux Phase 1, Apache-2.0, attribution in file header; no code copied) | + `Newton.hahn_root_isSlope` |
| `PuiseuxSeries.exists_root_mem_subfield`, `isAlgClosed` | YES (vendored, unchanged) | — |
| `Newton.*` (all), `Corner.*`, `GenP.*`, `Final150.*`, `Tab150.*`, `Conv.*`, `K.*`, W31P43 Defs/Dec/Gen/Sound | NO | YES |
| `W5.W5P1b_cstar_truncated_inconsistent` | NO | YES (W5-P1b, our earlier leg) |

Pairs present in both tracks: none yet with identical statements. Cureton's `newton_slope_scaling` (LaurentSeries rescaling) and our `Newton` slope API are different statements; OWN-track Puiseux root / algebraic closedness / Hensel splitting from scratch (`W32P43.Own.*`): **NOT STARTED — OPEN, ATTACK CONTINUING**. Agreement checks done: 0. Next: state `Own.PuiseuxRoot` identically to `exists_root_mem_subfield` and prove both; then `Own` Newton step + termination with index counter (gives `RamBound` too).

## Plants (PREREG sha 19c31b15…; addenda 1–2 logged before their results)

| Plant | Design | Result |
|---|---|---|
| PD | a=7,b=21 check against the 34 printed keys WITHOUT the C* disjunct | CAUGHT: EXIT=1, "decide proved that the proposition … is false" |
| PF | (9,36) first-edge block 51 against table with row ((9,36),(17/9,4)),(3,2),135 deleted | CAUGHT (same message) |
| PX | converse for F2 row ((5,20),(7/5,2)),(3,5) with deg 126 | CAUGHT (same message) |
| PS | sorry | CAUGHT: scan hit + `sorryAx` |
| PA | `axiom w32p43_fake` | CAUGHT: scan hit + axiom shown |
| PE | no-axiom theorem | CAUGHT: axparse marks NONE (not EXACT3) |
| PB, PB2, PB3 | false Newton facts (face card at γ=1; 1 ∈ slopes; slopes = {1}) | NOT ACHIEVED: EXIT=1 but the elaborator reported "did not reduce", not "is false"; per prereg the detector was not widened. The true witness passes the kernel and leanchecker. |

## Deviations
- Heavy (a,b) split by first edge (PREREG allowed; recorded). PF re-pointed to first-edge block 51 (Addendum 1).
- `CstarSys` restated in ¬∀ form (nested 103-fold ∃/∧ did not elaborate in 12 min; killed my own PIDs 3066625/3066627/3066779 and the DiagG probe 3088163/3088185 after /proc checks).
- `pllc` checks at `x_max = a`, not 50 (kernel deep recursion).
- Brandon's 21:00 order received mid-leg: REUSE bridge added; OWN Puiseux track not started.

## PIDs
All finished jobs; none of mine running at report time (runs/ empty after the gate). Final tar `/home/hatch/workspace/theorem-r-campaign/W32-P43_final.tar.zst` sha256 9fbba156d03dd5931f6d105efff321dcf17d23c3357321a9a39407d8f937731e (it contains the pre-gate REPORT; this REPORT supersedes it). Killed only my own: 3066625, 3066627, 3066779, 3088163, 3088185.

## Lessons
- W32-S-1: corner-sequence keys (not row data) make the ≤150 plant falsifiable (PD caught).
- W32-S-2: first-edge splitting cut (12,36) from >20 GB to 3 GB.
- W32-F-1: one module per (a,b) at M=50 exceeds 20 GB for (12,36) (killed twice) — split by first edge.
- W32-F-2: a 62-binder ∃ with 41 ∧ conjuncts stalls elaboration (>12 min); the ∀…→False form takes 5 s.
- W32-F-3: `decide +kernel` on `Finset ℚ` facts: a false statement is rejected but the message is "did not reduce", so a plant detector keyed on "is false" cannot catch it — design Newton plants over ℕ/ℤ data.
- W32-F-4: kernel deep recursion for `pllc 50` — exploit append-only structure.
- W32-F-5: the [GGV5] TeX was local under `guccione-papers/tex`, missed by an earlier narrower find.

## Next attack
1. OWN track: `W32P43.Own` Newton–Puiseux descent with an explicit index counter ⇒ `RamBound` + `EdgeHasRoot`, then `Own.PuiseuxRoot` stated identically to Cureton's, both proved (agreement pair 1).
2. `Cota` from a corrected "para la cota" ([GGV2] l.943–989), then `PLLCAlgComplete`.
3. GenCoreLL: start [GGV1] §4 corner lemmas in Lean (regular corner ⇒ valid edge).
4. Brandon picks a non-Gemini verifier for `audit/` (his call).
