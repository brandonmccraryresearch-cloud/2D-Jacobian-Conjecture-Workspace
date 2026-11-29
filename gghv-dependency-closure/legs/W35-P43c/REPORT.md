# W35-P43c REPORT — Prop 4.3 line, continuation (Theorem R wave 35)

**CLAIM.**
1. **Consumer query (S-333), on the compiled graph.** `W34P43.Central26` has no consumer. No constant in the campaign namespaces (10,131 constants walked) uses it. `GenCore K (PLpaper K)` occurs only as a carried premise. Nothing concludes it except from another `GenCore`-type premise.
2. **Dependency.** Read from [GGV2] TeX, grade C/I1 as a reading. [GGV1] Thm 2.6 (`\label{central}`) enters [GGV2] **only** through Prop "restriccion de direcciones" (TeX l.384–408). That proposition gives the **direction restriction** $(\rho,\sigma)<(1,-1)$, which is the `ρ+σ<0` clause of `W34P43.InDir`. It is **not** used for the witness clause (8) (`W34P43.Wit`). Clause (8) comes from Cor "[G,R]=R^i" (l.455–477) ← Prop "corchete que da potencia de R0" (l.439–453) ← [GGV1] Lemma 2.2 ("Lema Joseph") + Prop 2.1(2b) + Prop "existe R". This corrects the W35-P43 REPORT §8 wording, which routed clause (8) through Thm 2.6. So `Central26` does lie on the discharge path of `GenCore K (PLpaper K)`, but only for the `InDir` clause of each chain step.
3. **Central26, polynomial case.** Kernel theorems are proposed at 4K/I1:
   - D3, D4, D5 and D6 encoding lemmas.
   - Items (2), (3) and (4) of Thm "central", derived from its main equation $[F,\ell P]=\ell P$ by the dehomogenised short route (W35-S-2).
   - The endnote step: $A=[B,P_\ell]\ne0$, $[A,P_\ell]=0$ and $AF=BP_\ell$ give $[F,P_\ell]=P_\ell$.
   - A ρ = 0 edge test showing that `ρ ≠ 0` cannot be dropped.

   `Central26pos K` (Central26 with $0<\rho$) follows **conditionally** on `MainEq K`, which carries the first conjunct verbatim. `MainEq K` follows **conditionally** on `JosephData K`. Neither is a discharge. Item (5) is not done. D1 (the Laurent case) is out of scope.
4. **Sharpest reduced form of the P1 premise (Target 3).** Proposed kernel 4K/I1:
   - `cor_GR`, the algebraic core of [GGV2] Cor "[G,R]=R^i".
   - `wit_of_bp`: `BP ⇒ Wit`.
   - `genCore_paper_of_bp : GenCore K (PLbp K) → GenCore K (PLpaper K)`.
   - `prop43_le150_bp`, CONDITIONAL on `GenCore K (PLbp K)`.

   The witness clause is replaced by its cited input `BP`: $\ell P=\lambda R^m$ with $R=R_0^q$ non-monomial, plus the bracket-power equation $[L,\lambda R^m]=\mu R_0^s$. An edge test (F-605) shows the `st ≠ en` clause of `BP` is load-bearing. This is an implication with the premise carried. It is NOT a discharge.

**STATUS.** **Prop 4.3 stays OPEN — ATTACK CONTINUING.** `GenCore K (PLbp K)` is still a premise, and the enumeration link M1/M2 is not built. Central26 (Thm 2.6) is OPEN — ATTACK CONTINUING. Its sharpest sub-problem is `JosephData K` (below). Target 4 (R168 M1/M2) was not started.

Checks:
- Main gate (runs r7 and r8): PASS. The scan had 0 hits on `lean/W35P43c/*.lean`. All 49 `#print axioms` lines were exactly [propext, Classical.choice, Quot.sound]. leanchecker gave LC_EXIT=0 on W35P43c.Poly, W35P43c.Items and W35P43c.Red.
- Plants: 7 valid plants were run (PA–PF, PG v3), and all 7 were caught. Two earlier PG versions were invalid (parse errors) and are reported NOT RUN.
- Grades are PROPOSED. W35-V* verifies and W35-GA grades. All results are same-model, same-session: I1.

---

## 1. Results and proposed grades

All modules live in VM `Z=/home/hatch/workspace/theorem-r-campaign/W35-P43c`, `lean/W35P43c/`. Builds are in `$Z/build`.

### 1a. Consumer query (Target 1)
`lean/W35P43c/Query.lean` is a read-only metaprogram over the compiled environment and states no theorem.
- It imports W33P43.{PLLC, NewtonPair, Bracket, Cota}, W34P43.{Central, Bridge, Mult, Paper}, W35P43.{CZ, Close, Cons, Counter, Edge, Step, Gap} and W35P43c.Red.
- For each target it lists every "W…"-rooted constant whose type or value uses that target directly.
- The build took 17.1 s, peaked at 514 MB and exited 0. Log: `$Z/logs/b_Query.log`.

| target | consumers (direct) |
|---|---|
| `W34P43.Central26` | **none** |
| `W32P43.GenCore` | W33P43.prop43_le150, ce_le150_cstarRoute, prop43_le150_of_sub, genCore_mono; W32P43.genCore_of_LL, ce_deg_gt150_or_printed(_or_cstar); W34P43.prop43_le150_paper, genCore_abs_of_paper; W35P43.genCore_abs_of_paper_c, genCore_abs_of_paper_uc, **prop43_le150_paper_uc** (positive control, present); W35P43c.genCore_paper_of_bp, prop43_le150_bp. All uses are in the type only, i.e. GenCore is a premise or a conclusion from a GenCore-type premise. |
| `W34P43.PLpaper` | W34P43.{prop43_le150_paper, plPaper_base, genCore_abs_of_paper, plPaper_sub_plabs}; W35P43.{genCore_abs_of_paper_c, plPaper_sub_plabs_uc, plPaper_sub_plabs_c, genCore_abs_of_paper_uc, prop43_le150_paper_uc}; W35P43c.{plbp_sub_paper, genCore_paper_of_bp} |
| `W34P43.Wit` | AdmP (step, rec, recOn, casesOn, below.*), FinDir312, stEn_geo, W35P43.wit_map, W35P43c.wit_of_bp |
| `W33P43.GenCoreLL` | not present under that name (the query target name was wrong; disclosed, not used) |

Dependency in [GGV2] (arXiv:1605.09430, TeX in `legs/W34-P43/src/ggv2.tex`), grade C/I1 as a reading:
- Remark "parte inferior" (l.924) gets the directions in $](0,-1),(1,-1)[$ from [GGV1] Def 4.3 + Prop "restriccion de direcciones". That proposition's proof (l.384–408) is the only place [GGV1] Thm 2.6 is cited in [GGV2] (grep: one hit, l.396).
- The same remark gets conditions (3), (4), (5) and (8) from Prop "existe R", Remark "en de R" and Cor "[G,R]=R^i".
- Cor "[G,R]=R^i" ← Prop "corchete…" ← [GGV1] Lemma 2.2 (l.443) and Prop 2.1(2b) (l.447).
- Prop "existe R" ← vdE 10.2.6 / 10.2.1, [GGV1] Prop 1.13 and Prop 2.1(2b) (l.413–428).

### 1b. Central26, polynomial case (Target 2)
LEAN_PATH (all theorems in this section and in 1c):
`$Z/build:$T/W35-P43/build:$T/W34-P43/build:$T/W33-P43/build:$T/W32-P43/build:$T/W31-P43/puiseux_phase1/build:$T/W14-ZAR/build_full` + every `$T/o5/.lake/packages/*/.lake/build/lib/lean`, with T=/home/hatch/workspace/theorem-r-campaign.

One-file `#print axioms` script: `$Z/lean/W35P43c/Ax.lean`. It imports W35P43c.Red and covers all 49 theorems. Run it from `$Z/lean`.

Every row below is proposed 4K/I1.

| theorem | module | content |
|---|---|---|
| `coeff_X_mul_derivative`, `coeff_mul_low`, `coeff_mul_high`, `coeff_identity` | W35P43c.Poly | one-variable helpers |
| `low_main`, `high_main` | W35P43c.Poly | for $a f p'-b p f'=c p$, $c\ne0$: at the bottom, either ($t=1$ and $(as-b)f_1=c$) or ($t=0$ and $as=0$); at the top, either ($t=1$ and $(an-b)f_1=c$) or ($t\ge2$ and $an-bt=0$) |
| `low_diag`, `high_diag` | W35P43c.Poly | the diagonal cases are impossible ($b,c\ne0$; the top case needs char 0) |
| `jac_paper` (rfl), `jac_XY`, `jac_mul_left`, `jac_self` | W35P43c.Items | **D5**: the bracket encoding is the paper's $[P,Q]$ (GGV1 l.175) |
| `ne_zero_of_vW_pos` | W35P43c.Items | **D6**: $v(P)>0\Rightarrow P\ne0$ (the `vW 0 = 0` convention is harmless) |
| `vW_of_homD`, `homD_iff_hom_vW`, `lead_coeff_of_mem`, `mem_filter_of_lead`, `lead_homD`, `lead_ne_zero` | W35P43c.Items | **D4**: `HomD … (ρ+σ) F` ⟺ $F$ homogeneous with $v(F)=\rho+\sigma$ (for $F\ne0$); $\ell(P)$ is homogeneous and nonzero |
| `stEn_unique` (needs $\rho\ne0$), `stEn_exists`, `low_facts`, `high_facts` | W35P43c.Items | **D3**: StEn is well defined and is the paper's st/en for $\rho\ne0$ |
| `main_dh` | W35P43c.Items | dehomogenisation of $[F,R]=R$ |
| `item4_of_mainEq` | W35P43c.Items | char 0, $\rho\ne0$, $u\ne0$, $F\ne0$ homogeneous of degree $\rho+\sigma$, $[F,R]=R$ ⇒ every StEn pair of $R$ is off the diagonal (item (4)) |
| `item2_of_mainEq`, `item3_of_mainEq` | W35P43c.Items | same hypotheses (without $u\ne0$) ⇒ $st(R)\times st(F)=0$ or $st(F)=(1,1)$, and likewise for en (items (2), (3); **D2**) |
| `central_eq_of_div` | W35P43c.Items | endnote of Thm "central" (any field) |
| `central26pos_of_mainEq` | W35P43c.Items | `MainEq K → Central26pos K`. **CONDITIONAL**: the first conjunct is carried, so this discharges item (4) only. No grade for the carried part. |
| `mainEq_of_joseph` | W35P43c.Items | `JosephData K → MainEq K`. **CONDITIONAL**. |
| `jac_F1_R1`, `stEn_R1`, `edge_rho0`, `item4_needs_rho` | W35P43c.Items | **F-605 edge test** at $(\rho,\sigma)=(0,1)$: $R_1=y(1+x)^2$, $F_1=xy(1+x)$, $[F_1,R_1]=R_1$, and $(1,1)$ is a StEn start point. So `item4_of_mainEq` with `ρ ≠ 0` dropped is false (kernel). |

D1 (Laurent case) is out of scope. Item (1) ($F\in L$) holds trivially because $F$ is an `MvPolynomial`. Item (5) (the $G_i$ recursion) is not formalised.

### 1c. Reduced P1 premise (Target 3), module W35P43c.Red
Every row below is proposed 4K/I1.

| theorem | content |
|---|---|
| `jac_pow_right`, `jac_C_mul_right`, `jac_C_mul_left`, `jac_pow_pow`, `natCast_ne_zero_mv` | helpers |
| `cor_GR` | char 0, $R_0\ne0$, $q\ge1$, $m\ge2$, $\lambda,\mu\ne0$, $[L,\lambda(R_0^q)^m]=\mu R_0^s$ ⇒ $[(\lambda m/\mu)L R_0^{t},R_0^q]=(R_0^q)^{(s+1)(m-1)}$, where $t=(s+2)q(m-1)-s$ ([GGV2] Cor "[G,R]=R^i" with $j=s+2$, so $i>0$) |
| `wit_of_bp` | `BP K ρ σ st en → Wit K ρ σ st en` (homogeneity via `IsWeightedHomogeneous.mul/.pow`) |
| `plbp_sub_paper` | `PLbp K a b → PLpaper K a b` |
| `genCore_paper_of_bp` | `GenCore K (PLbp K) → GenCore K (PLpaper K)`. **CONDITIONAL** (premise carried). |
| `prop43_le150_bp` | the ≤150 form of Prop 4.3 from `GenCore K (PLbp K)`. **CONDITIONAL**. |
| `jac_edge`, `stEn_x`, `homD_x`, `homD_xy`, `bp_edge_monomial` | **F-605 edge test** at $(\rho,\sigma)=(1,-2)$ (in `InDir`): $R_0=x$, $q=1$, $m=2$, $L=xy$, $\lambda=-1$, $\mu=2$, $s=2$ satisfy every BP clause except $st\ne en$, and the only StEn pair of $x$ is $(1,0),(1,0)$ |

## 2. Controls and plants
All plants were created on the VM only (`$Z/plants/W35P43cP/`). Their shas are sealed in PREREG.md (sha 2950c810…), ADDENDUM1 (005f6848…), ADDENDUM2 (b7fe79ac…) and ADDENDUM3 (2286e5d8…), each posted to the board before the run it governs.

| plant | type | result |
|---|---|---|
| PA | planted `sorry` (item4 without ρ ≠ 0) | **run + caught**: scan hit; axioms include `sorryAx` |
| PB | declared axiom (low_main without the t = 0 branch) | **run + caught**: scan `^axiom` hit; axioms include `pb_cheat` |
| PC | false statement (central_eq_of_div without A ≠ 0), same script | **run + caught**: build EXIT=1 |
| PD | false statement (item2 without the ∼ branch) | **run + caught**: build EXIT=1 |
| PE | false statement ($[F_1,R_1]=F_1$) | **run + caught**: build EXIT=1 |
| PF | false statement (cor_GR with $m\ge1$), same script | **run + caught**: build EXIT=1 |
| PG v3 | leanchecker-style cheat (`pg_false : False := True.intro`, added via `addDecl` under `debug.skipKernelTC`) | **run + caught**: the build accepted it (EXIT=0, so the cheat got in); the scan hit `skipKernelTC`; leanchecker LC_EXIT=1 with "(kernel) declaration type mismatch, 'pg_false' has type True but it is expected to have type False" |
| PG v1, PG v2 | parse errors (doc comment before `set_option … in`; structure-instance line break) | **NOT RUN** (invalid plants, not counted as caught) |

The ρ = 0 and monomial edge tests are kernel theorems (not plants). They show that the two hypotheses they target are load-bearing.

## 3. Deviations
- The W35-P43 REPORT §8 said clause (8) comes from Thm 2.6 "through Cor [G,R]=R^i". From the [GGV2] text, Thm 2.6 feeds only the direction restriction (the `InDir` clause). This report corrects that wording.
- The consumer query is a direct-use walk over the type and value of each constant, not a transitive closure. That is enough for "who consumes X".
- The query target `W33P43.GenCoreLL` does not exist under that name. It was disclosed and not used.
- Plants PG v1 and v2 were invalid. Each re-issue was sealed (ADDENDUM2, ADDENDUM3) before it ran.
- One lcplant invocation (r9a) silently did nothing because `$Z` was inside single quotes in `su -c`. It was re-run correctly, and the stale logs were not used.
- `Items.lean` builds in about 6 s once its imports' oleans exist. The earlier 80 s runs were the failing ones.
- Target 4 (R168 M1/M2) was not started.

## 4. Live PIDs
None. All my jobs finished: seq r1–r8, lcplant, and the gates. The runs/*.pid files are removed on exit. W35-P43's PIDs 477831, 481435 and 489078 were not mine and were not touched. Ledger: `$Z/heavy.txt`. Peak private memory was 568 MB per job (cap 12 GiB). / had 20 GB free at the end.

## 5. Lessons
- **W35-F-1.** A plant that fails to parse is not "caught". Check that a plant's failure is the failure its detector names. Two PG versions died at parse and would otherwise have been counted as builds that failed.
- **W35-F-2.** `$Z` inside single quotes in `su - hatch -c '…'` expands in hatch's shell, where it is unset. The command then ran nothing, and the logs I read were stale. Use double quotes with `\$Z` expanded by root, or absolute paths.
- **W35-F-3.** In this Mathlib (Lean 4.34.0), `MvPolynomial.coeff` / `coeff_zero` are not usable as constants in `congrArg (coeff m)`. Use `congrArg (fun p => p.coeff m)` and `simp`. Also, `Finset.mem_antidiagonal` resolves to a 3-set lemma; use `Finset.HasAntidiagonal.mem_antidiagonal`, or `simp at h`.
- **W35-S-3.** The compiled-graph consumer query (an environment walk with a positive control) is cheap: 17 s, 0.5 GB. It should replace source greps for S-333 questions.
- **W35-S-4.** `debug.skipKernelTC` + `addDecl` gives a real leanchecker-only plant. The elaborator accepts it, and only leanchecker catches it. It is a reusable template for the "leanchecker-style cheat" plant class.

## 6. Next attack
1. **`JosephData K` → `MainEq K` → `Central26pos K`.** The sharpest sub-problem is [GGV1] Lemma "Lema Joseph" (l.620): $\exists G_0\in K[P,Q]$ with $[\ell G_0,\ell P]\ne0$ and $[[\ell G_0,\ell P],\ell P]=0$, plus the [J] Lemma 2.2 divisibility $[\ell G_0,\ell P]\mid \ell G_0\,\ell P$ with a homogeneous quotient. Check which part of Joseph 2.2 (Run 7, F1/I1) is actually in Lean. The dimension-count route has Prop 2.1(2b) in the kernel. The quotient's homogeneity is free from `IsWeightedHomogeneous` once divisibility holds.
2. **`GenCore K (PLbp K)`.** Each chain step needs:
   - (a) the `InDir` clause, from Prop "restriccion de direcciones", which needs `Central26pos` + Cor "cassier nouges";
   - (b) `BP`, from Prop "existe R" (vdE 10.2.6/10.2.1 + [GGV1] Prop 1.13 + Prop 2.1(2b), the last already kernel) and Prop "corchete" (Joseph + 2.1(2b));
   - (c) the global layer: chain completeness, `Adm`, `MNk`, and the degree identity from the minimal standard pair ([GGV1] Cor 5.21).

   Next: state "existe R" as a kernel target, since its 2.1(2b) part is already kernel.
3. Item (5) of Thm "central" (the $G_i$ recursion), if a consumer needs it. The compiled graph shows none today.
4. R168 enumeration link M1/M2, as in the brief.

## 7. Artefacts
- VM: `$Z/REPORT.md`, `$Z/PREREG.md` + `PREREG_ADDENDUM{1,2,3}.md` (+ `.sha256`), `$Z/provenance/PROVENANCE.md`, `$Z/logs/`, `$Z/plants/`.
- Tar (no .lake, olean or ilean): `/home/hatch/workspace/theorem-r-campaign/W35-P43c_final.tar.zst` + `.sha256`.
- Local mirror: `~/workspace/research/theorem-r-campaign/legs/W35-P43c/` (REPORT.md, PREREG*, provenance/, lean/, code/).
- Git: commit on local branch `w35-p43-2026-11-29` (worktree `~/workspace/research/wt-w35-p43`), files under `gghv-dependency-closure/lean/W35P43c/`. Not pushed.
