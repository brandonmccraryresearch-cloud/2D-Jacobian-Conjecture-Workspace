# Puiseux/ — vendored Cureton Puiseux formalization + adaptation files

## Provenance (vendored files)

Upstream: https://github.com/deancureton/Puiseux, HEAD
`73e78681d7bb78ddb202e29cb92ab3c16b723126` (2026-07-31, "more golf"),
Dean Cureton, Apache 2.0 (see `LICENSE` in this directory).

Vendored 2026-11-11 (Puiseux ADAPT Phase 1, uncommitted working files —
no filing/pushes until G2 validation per the standing gate):

| File | Lines | md5 at vendoring (upstream HEAD) |
|---|---|---|
| `Puiseux/Basic.lean` | 194 | `d8875d6c863d6fb9385f5134ca17972b` |
| `Puiseux/HenselSplitting.lean` | 129 | `725d748cd264cfd1164ff2a29592110f` |
| `Puiseux/Algebraic.lean` | 124 | `293d96dac7d00e1641a46c117e0f1d37` |
| `Puiseux/AlgClosed.lean` | 397 | `c84d5948174c40938080bfe819f72f91` |
| `Puiseux.lean` (root) | 5 | `5a4b037b3891f4a56de8cf76bc0bc2d9` |

Build pin (verified): Lean 4.34.0, Mathlib `5ed29652…` (the
`branches_a_b/lean` project's `.lake/packages`, rev `v4.34.0`).
Upstream pins Lean `v4.33.0-rc1` and floating Mathlib `master`; the
build against the programme pin is the stronger, verified result —
no version-upgrade work was needed.

Changes vs upstream (recorded here, not silently):
- `AlgClosed.lean`: the 8 `if_pos`/`if_neg` deprecation warnings
  (ll. 226, 239, 240, 242, 244, 246, 259, 338) fixed — see the
  Phase 1 log for the exact replacement. All other lines byte-identical
  to upstream HEAD at vendoring.
- No other vendored file was modified.

## New files (adaptation, this programme)

| File | Content | Phase |
|---|---|---|
| `Puiseux/Thm73Data.lean` | `PiRoot`, `Thm73Data`, `leg5_*` / `leg12_*` vendored from the leg-12 campaign file, WITH the §5.1 interface repair (`PiRoot.hlam : 0 ≤ lam`, minor `lam := 0`). Source: `research/tooling/phase4_campaign/leg12_puiseux/leg12_puiseux_2026-11-07.lean` (427 lines; leg-5 lines 1–384 md5 `0d75ba0ec362a1017f72527f3a549560`; whole-file md5 `43c282e70dacee736276e528668bee5b`). Vendored md5 `9f3e77b6d1b2c08f117ccb962acd40be` (455 lines: +22-line vendoring header, +6-line PiRoot doc note, +3-line appendix header update). Re-verified in-tree: exit 0, 11m31s wall, zero errors/warnings. The §5.2 (2,14) D-values are NOT changed here. | 1 |
| `Puiseux/Valuation.lean` | A2 — `PuiseuxSeries.val : AddValuation (PuiseuxSeries K) (WithTop ℚ)` (comap of `HahnSeries.addVal ℚ K` along the subfield subtype) + API (`val_apply`, `val_zero`, `val_eq_top_iff`, `val_eq_order`, `val_div`, `val_C`, `addVal_toHahn_one`, `val_toHahn_one`). 117 lines, md5 `f87e04aafe6b0887a6c34cfac2aa792b`. Compiled in-tree: exit 0, 24.7s wall, zero errors/warnings. NOTE: requires `@[expose] public section` (Lean 4.34 module system — without it the declarations land in `.olean.private` and are invisible to importers; diagnosed 2026-11-11, see phase_logs.md). | 1 |
| `Puiseux/DegXBridge.lean` | A3 — `polyMapAtInfty : K[X] →+* LaurentSeries K` (`X ↦ single (-1) 1`), `embAtInfty`, `embPuiseux`, main compatibility `val_embAtInfty : val (embPuiseux r) = ↑(-r.intDegree)`, `val_embAtInfty_zero`, `evalXY` (def only, consumed by B1). 226 lines, md5 `2f409cd9e5b574a4a74d915d0295eb04`. Compiled in-tree: exit 0, 4.3s wall, zero errors/warnings. Sign convention `degQ := -val` confirmed against the repaired interface (see phase_logs.md §A3-sign). | 1 |
| `Puiseux/PiRoots.lean` | B1 | 2 |
| `Puiseux/FinalRoots.lean` | B2–B3 | 2 |
| `Puiseux/LemaAuxiliar.lean` | B4 | 3 |
| `Puiseux/InterFormulas.lean` | B5 | 3 |
| `Puiseux/Thm73.lean` | B6 | 4 |
| `Puiseux/Link84.lean` | B0 wiring | 4 |

## Build mechanics (decided Phase 1 — see phase_logs.md)

Standalone `--root`/`LEAN_PATH` route (NOT the `Jacobian` lake lib):
compile each file with the absolute Lean 4.34.0 binary,
`--root=<this lean/ dir>`, `-o` into the adaptation build dir
`~/workspace/goals/gghv-dependency-closure/hidden_files/phase4/puiseux_adapt/build/lib/lean/`,
with `LEAN_PATH` = that build dir + the pinned Mathlib package olean dirs.
Never invoke the elan proxy; never `lake build` in the `Jacobian` project
for this tree.

## Grades

Vendored Cureton theorems re-verified in-tree in Phase 1 (exit 0,
axioms exactly `[propext, Classical.choice, Quot.sound]`, `sorryAx` 0).
`link_84` stays CONDITIONAL (on B0) throughout this adaptation.
