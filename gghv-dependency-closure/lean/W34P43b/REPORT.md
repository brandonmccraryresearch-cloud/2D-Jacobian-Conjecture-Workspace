# W34-P43b REPORT — HeightRoot (unbounded-denominator case) and the REUSE/OWN table

**CLAIM.** For every algebraically closed field $K$ of characteristic 0, all of the following are now Lean kernel theorems in OWN code, with no Cureton import or constant:
- `W33P43b.Own.HeightRoot K`, for general (unbounded-denominator) Hahn supports;
- W32-P43's named premise `W32P43.EdgeHasRoot K`, for general Hahn coefficients;
- `IsAlgClosed (HahnSeries ℚ K)`.

The route is a general-support Hensel lemma (`henselG`) by quadratic Newton iteration, with a coefficientwise $\omega$-limit (`exists_lim`). The char-0 Taylor shift then drives a strictly descending height induction (`root_heightG`).

**Answer to the coordinator (PS-W34-9 flag).** No consumer on the Prop 4.3 / GenCore path needs the unbounded case. The compiled dependency graph shows this mechanically: in a 1,406-theorem path, the only theorems whose constant closure reaches `W32P43.EdgeHasRoot` or `W33P43b.Own.HeightRoot` are their own producers (§3). The pattern-seeker is right that the case is off-path. The effort stayed small: two compile-fix cycles, about 2 minutes of build time, and no further investment is planned.

**STATUS.**

| Check | Result |
|---|---|
| G1 builds (Hensel, Height, DepLib4, Dep4) | PASS, EXIT=0 |
| G2 `#print axioms` | PASS: 14/14 EXACT3 |
| G3 forbidden-token scan | PASS: 0 hits |
| G4 leanchecker on both main modules | PASS: LC_EXIT=0 |
| G5 controls | PASS: 2/2 EXACT3 |
| G6(a) DepLib4 | PASS: VERDICT CLEAN |
| G6(b) srcdeps | PASS: VERDICT CLEAN, on both the sealed tool and the fixed tool |

Plants: 8 of 9 CAUGHT under the sealed rules. PI is PARTIAL: detector (a) caught it. The sealed detector (b) missed it, because it failed open on a module with no source. It was fixed after the run (srcdeps2) and the fix catches it. Details in §4 and §5.

Proposed grades: kernel results 4K/I1. The reading that these are faithful to the classical Hahn/MacLane–Kaplansky statement is B. W34-V* verifies and W34-GA grades.

## 1. Results (module `W34P43b.Own.*`, namespace `W34P43b.Own`)

| Theorem | Module | Statement (abridged) |
|---|---|---|
| `exists_lim` | Hensel | A sequence $w_n$ whose coefficients below $B_n$ stabilise, with $B$ monotone and unbounded in ℚ, has a Hahn-series limit $L$ that agrees with $w_n$ below $B_n$. Well-foundedness: below any bound the support lies in a single iterate's support. |
| `eval_add_sum`, `ge_eval_add`, `int0_inv`, `eq_zero_of_ge`, `int0_hasse`, `Ge.*` (12 lemmas) | Hensel | Valuation bookkeeping (`Ge M a` means support $\ge M$). Taylor remainder: if $\mathrm{Ge}\,M\,y$, then $f(x+y)-f(x)-f'(x)\,y$ has `Ge (2M)`. |
| `henselG` | Hensel | $f\in (\mathrm{Hahn}\,ℚ\,K)[X]$ with all coefficients of nonnegative order, $f_0$ with zero constant term, and $f_1$ with nonzero constant term ⇒ $\exists w$ with $f(w)=0$ and $\mathrm{ord}\,w>0$. |
| `taylor_heightG` | Height | $\mathrm{Height}\ r\ f$ with $r\ge2$ ⇒ some $u$ with positive order such that `taylor u f` has height $r$ and vanishing $(r-1)$-coefficient (char 0). |
| `root_heightG`, `heightRoot` | Height | `W33P43b.Own.HeightRoot K` for `[IsAlgClosed K] [CharZero K]`. |
| `edgeHasRoot` | Height | `W32P43.EdgeHasRoot K`, via W33's `edgeHasRoot_of_heightRoot`. |
| `exists_root_monic`, `isAlgClosed_hahn` | Height | Every monic polynomial of positive degree has a root; `IsAlgClosed (HahnSeries ℚ K)`. |
| `henselG_needs_h0` | Height | Control: with $h_0$ dropped, `henselG` is false. Witness $f=Y-1$. |
| `ge_eval_add_not3` | Height | Control: the remainder bound fails with $3M$ in place of $2M$. Witness $f=Y^2$, $y=\mathrm{single}\,1\,1$. |

The bounded-denominator hypothesis `PN N` of W32 `root_height` is gone. It was used only by `hensel1`, which goes through $K[[t]]$, and by the ramification counter. With a general-support Hensel, the height induction terminates on its own, because the Taylor shift makes the height drop strictly at each step.

**Exact locations for the coordinator's axiom re-run.**
- VM sources: `/home/hatch/workspace/theorem-r-campaign/W34-P43b/lean/W34P43b/Own/{Hensel,Height}.lean`.
  - Hensel sha256 `74fe0129736494786dccde89db929f40039090bb1ae01536a93f709503425379`.
  - Height sha256 `f30ba25a4b26f7540df4e063cdf3547387551efa9c1225310f2412e44be2c559`.
- Axiom file: `lean/W34P43b/Ax.lean`, sha256 `49d0c012…5453`.
- Oleans: `/home/hatch/workspace/theorem-r-campaign/W34-P43b/build/`.
- LEAN_PATH comes from `code/env.sh`, in this order: `W34-P43b/build`, `W33-P43b/build`, `W32-P43b/build`, `W32-P43/build`, `W31-P43/puiseux_phase1/build`, `W33-P43/build`, then the o5 Mathlib packages.
- Toolchain: Lean 4.34.0, commit 293d5d0c, at `/home/brandonmccrary_research2_gmail_c/toolchain/bin/lean` (sha256 `e8baaa71…5550`).
- leanchecker sha256 `ccef1bfe…fcbe`.
- Re-run command: `su - hatch -c '. …/W34-P43b/code/env.sh; cd …/W34-P43b/lean; lean W34P43b/Ax.lean'`.

## 2. Gate run g1 (all.sh, PID 3924731, 2026-11-29 10:53:27Z–11:13:09Z, finished, `.done` present)

- **Clean rebuild.** Hensel built in 6.1 s at peak 0.52 GB, Height in 7.1 s at 0.56 GB, DepLib4 in 2.0 s.
- **Ax.** AX_EXIT=0, 14/14 EXACT3 (`logs/final_g1/ax_verdict.log`).
- **Scan.** `SCAN_MAIN_HITS=0`. No file imports Puiseux directly.
- **leanchecker.** Hensel LC_EXIT=0; Height LC_EXIT=0.
- **Dep4.** Run over W34P43b.Own.Height, W33P43b.{Agree,Own.Edge}, W32P43b.Own.Agree, W32P43.{Bridge,Final150,Conv,Corner} and W33P43.{Cota,PLLC,Bracket,NewtonPair}. Result: 1,406 theorems, VERDICT CLEAN, EXIT=0, wall time 462 s, peak 0.63 GB.
- **srcdeps.** Main-path run: VERDICT CLEAN. W33P43 run: VERDICT CLEAN.

## 3. REUSE/OWN table (target 2) and consumer report: `TABLE_v4.md`

- 1,406 theorems are on the path.
  - 25 reach any Cureton constant.
  - 13 reach a Cureton theorem.
  - **0 OWN-class theorems reach Cureton.**
- All 28 W34P43b.Own theorems in the table (20 in Hensel, 8 in Height, auxiliary equation lemmas included) have CURETON=0.
- Cureton is still reached only by the agreement modules (`W33P43b.Agree`, `W32P43b.Own.Agree`) and the REUSE bridge, the same as at W33 close. Brandon's rule is "Reuse Cureton with attribution and write all of it ourselves"; the OWN side now also covers general Hahn coefficients.

**Consumer report.** This is a new tool column, TGT. It lists which named premise Props each theorem's path-constant closure reaches:
- `W32P43.EdgeHasRoot` is reached by 2 theorems: `W33P43b.Own.edgeHasRoot_of_heightRoot` (the producer reduction) and `W34P43b.Own.edgeHasRoot` (the producer).
- `W33P43b.Own.HeightRoot` is reached by 3 theorems: the two above, plus `W34P43b.Own.heightRoot`.
- `W32P43.RamBound` is reached by 1 theorem: `W32P43.Own.ramBound` (the producer).
- `W33P43.prop43_le150` (the ≤150 headline under `GenCore K PLabs`) has PATHCONSTS=2391, CURETON=0 and TGT=[].
- So no theorem on the Prop 4.3 / GenCore path takes any of the three as a hypothesis.

This agrees with the source:
- The docstring of `prop43_le150` in `W33P43/Cota.lean` says "no `EdgeHasRoot`, no `RamBound`".
- `W32P43/Corner.lean` only *defines* the two premises. No theorem there uses them.
- A grep over the wave-34 leg sources finds no other user.

**Scope of the answer.** It covers the imported campaign modules listed in §2. A future GenCore discharge that wants Newton–Puiseux at infinity for a polynomial pair only needs the Puiseux-coefficient form. Its coefficients have bounded denominators, as PS-W34-9 says, and W32 already proves that form: `W32P43.Own.edgeHasRootP` and `ramBound`. The unbounded case adds generality the path does not use. Its value is that it closes the named premise *literally as stated* and adds `IsAlgClosed (HahnSeries ℚ K)` to the OWN library. **Recommendation:** no further unbounded-case work on this path.

## 4. Controls and plants (PREREG sealed 2026-11-29T10:49:11Z, `PREREG.sha256`)

| Plant | Observed | Verdict |
|---|---|---|
| PS (`sorry`) | scan 2, `sorryAx` in axioms, axparse BAD:sorryAx | CAUGHT |
| PA (fake axiom) | scan 1, axparse BAD:w34p43b_fake | CAUGHT |
| PF (henselG without $h_0$) | EXIT=1; main `henselG_needs_h0` EXACT3 | CAUGHT |
| PL (remainder bound $3M$) | EXIT=1; main `ge_eval_add_not3` EXACT3 | CAUGHT |
| PN ($2^3<7$) | EXIT=1 | CAUGHT |
| PE (`1+1=2`) | axparse NONE | CAUGHT |
| PI (OWN module reaching Puiseux.Basic through PIMid) | (a) DepPlant4: `VERDICT VIOLATION W34P43bP.PISneak`. (b) sealed srcdeps: **VERDICT CLEAN** (missed). | **PARTIAL** (see §5) |
| PK (OWN theorem using a Cureton lemma) | DepPlant4: `VERDICT VIOLATION w34p43b_pk` (CURETON=20) | CAUGHT |

Note on PF and PL: these plants fail on tactic errors (`simp made no progress`, `linarith failed`). Their falsity is established by the main-side kernel counter-witnesses, as the sealed rule requires. The optional G5 witness (a polynomial with non-$(1/N)ℤ$ coefficients satisfying henselG's hypotheses) was not built. That is not needed, given §3.

## 5. Deviations

1. **G6(b) / PI miss.** The sealed `code/srcdeps.py` had no plants directory in its roots. It printed `WARN no source` and then `VERDICT CLEAN`, so it failed open.
   - The fix is `code/srcdeps2.py` (sha256 `a68b71b5…2e05`), written after the run and disclosed here. It adds the plants root and makes a module with no source `VERDICT NOSOURCE`.
   - On the PI plant it gives `VERDICT VIOLATION W34P43bP.PISneak` and `… PK`.
   - On the main path it gives `VERDICT CLEAN`. A nonexistent module gives `VERDICT NOSOURCE` (`logs/final_g1/final_g1b/src2.log` locally; `logs/final_g1b/src2.log` on the VM).
   - The main-path verdict does not depend on the fix, because all main sources were found under the sealed roots.
2. **Two compile fixes before sealing the result.** A `mem_support` projection in Hensel, and a `split_ifs`/`first` layout in Height's `henselG_needs_h0`. Both were made before g1; g1 built the fixed files.
3. **Extra checks beyond PREREG.** The table and tool also have a consumer column (TGT), added for the coordinator's question. It does not change the VERDICT rule.

## 6. Still-running PIDs

None. all.sh PID 3924731 finished and its pidfile was removed. No heavy jobs remain (`heavy.txt` has the single g1 entry).

## 7. Commits

Branch `w34-p43-2026-11-29`, worktree `~/workspace/research/wt-w34-p43`, W34P43b paths only:
- `6c58892`: sources plus tool.
- A follow-up commit adds this report and `TABLE_v4.md` under `gghv-dependency-closure/lean/W34P43b/`.
- Nothing was pushed, merged or sent.

## 8. Lessons (proposed)

- **W34-F-1.** A source-level detector must fail closed on a missing source. srcdeps printed CLEAN after "no source", so PI's second detector missed. Fix: srcdeps2 returns NOSOURCE. Add a "nonexistent module ⇒ NOSOURCE" self-test to every detector run.
- **W34-S-1.** For value group ℚ, Hahn algebraic closedness needs no transfinite construction. Quadratic Newton iteration has exponent bounds $2^n c$ that are unbounded because ℚ is archimedean, and an $\omega$-limit suffices. The char-0 Taylor shift makes the height drop strictly, so `HeightRoot` reduces to a simple-root Hensel lemma.
- **W34-S-2.** Before investing in a premise, run a consumer query (TGT column) on the compiled graph. It answered PS-W34-9 mechanically in a single tool run.

## 9. Next attack

Target (1) is closed in the kernel. The path has no remaining OWN/Puiseux gap: `EdgeHasRoot`, `RamBound` and `HeightRoot` are all theorems, and none is consumed.

The next useful step is not on this leg's side. If a future GenCore discharge needs Newton–Puiseux at infinity, it should instantiate `W32P43.Own.edgeHasRootP` and `ramBound` directly, or the now-general `edgeHasRoot`. W34-V* should replay `Ax.lean` and leanchecker with the LEAN_PATH in §1.

Artefacts:
- VM tar: `/home/hatch/workspace/theorem-r-campaign/W34-P43b_final.tar.zst` (sha256 in `W34-P43b_final.tar.zst.sha256` beside it).
- Local mirror: `~/workspace/research/theorem-r-campaign/legs/W34-P43b/`.
