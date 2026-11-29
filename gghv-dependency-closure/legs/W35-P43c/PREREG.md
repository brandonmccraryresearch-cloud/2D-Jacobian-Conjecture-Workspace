# W35-P43c PREREG (frozen before any build result)

Leg W35-P43c, Theorem R wave 35 (Prop 4.3 line, continuation). Written 2026-11-29 ~17:25Z, after the sources were pushed and the plants created, BEFORE the first build of any W35P43c module. Grades are proposed (W35-V* verifies, W35-GA grades).

## Target 1 — consumer query (S-333)
`lean/W35P43c/Query.lean`: a read-only metaprogram over the compiled environment (imports W34P43.Central, W34P43.Bridge, W35P43.{Cons,Close,Edge,Counter}, W35P43c.Items). For each target (`W34P43.Central26`, `W32P43.GenCore`, `W34P43.PLpaper`, `W33P43.GenCoreLL`, and this leg's `MainEq`, `JosephData`, `Central26pos`) it lists every constant with root namespace starting with "W" whose type or value uses it. Positive control (must appear, else the query is broken): `W35P43.prop43_le150_paper_uc` uses `W32P43.GenCore`. Prediction (from source reading, to be checked): `W34P43.Central26` has NO consumer; `GenCore K (PLpaper K)` is consumed by `prop43_le150_paper(_uc)`, `genCore_abs_of_paper(_c,_uc)`; Central26 is NOT on any compiled path to GenCore.

## Target 2 — claims to test (Central26, polynomial case)
- C1 `low_main`, `high_main` (Poly.lean): for $a f p' - b p f' = c p$, $c \ne 0$, lowest/highest index $s,t$ (resp. $n,t$): bottom: ($t=1$ and $(as-b)f_1=c$) or ($t=0$ and $as=0$); top: ($t=1$ and $(an-b)f_1=c$) or ($t\ge2$ and $an-bt=0$). `low_diag`, `high_diag`: $as=b$ (resp. $an=b$), $b\ne0$, $c\ne0$ impossible (top: char 0).
- C2 `item4_of_mainEq`: char 0, $\rho\ne0$, $R$ homogeneous of degree $u\ne0$, $F\ne0$ homogeneous of degree $\rho+\sigma$, $[F,R]=R$ ⇒ every StEn pair of $R$ is off the diagonal (Thm "central" item (4), W34 encoding).
- C3 `item2_of_mainEq`, `item3_of_mainEq`: same hypotheses (no $u\ne0$) ⇒ $st(R)\times st(F)=0$ or $st(F)=(1,1)$; same for en (items (2),(3)).
- C4 D-items: D3 `stEn_unique` (ρ ≠ 0), `stEn_exists`; D4 `homD_iff_hom_vW`, `vW_of_homD`; D5 `jac_paper` (rfl), `jac_XY`; D6 `ne_zero_of_vW_pos`; `lead_homD`, `lead_ne_zero`.
- C5 `central_eq_of_div` (endnote of Thm "central"): $A=[B,P_\ell]\ne0$, $[A,P_\ell]=0$, $AF=BP_\ell$ ⇒ $[F,P_\ell]=P_\ell$.
- C6 `central26pos_of_mainEq` (CONDITIONAL on `MainEq K`; first conjunct carried — NOT a discharge), `mainEq_of_joseph` (CONDITIONAL on `JosephData K`).
- C7 edge-case test (F-605) `edge_rho0`, `item4_needs_rho`: at $(\rho,\sigma)=(0,1)$, $R_1=y(1+x)^2$, $F_1=xy(1+x)$, $[F_1,R_1]=R_1$, $(1,1)$ is a StEn start point; the ρ ≠ 0 hypothesis cannot be dropped.

Gate per reported theorem: build rc 0; scan regex `\b(sorry|admit|native_decide)\b|^axiom |skipKernelTC|implemented_by|extern` clean on lean/W35P43c/*.lean; `#print axioms` exactly [propext, Classical.choice, Quot.sound] for reported theorems (helpers may print a strict subset; never padded); leanchecker EXIT 0 on W35P43c.Poly and W35P43c.Items.

## Plants (created ON THE VM only, plants/W35P43cP/; never on the board). All run BEFORE the verdicts on their twins.
| plant | sha256 | twin | falsity witness | detector (caught iff) |
|---|---|---|---|---|
| PA | 5acce74f4699adcba2846897f08bd769932482b8bee2ec3124c53b801e6c4b3b | item4_of_mainEq with ρ ≠ 0 dropped; proof `sorry` | ρ=0, σ=1, $R_1=y(1+x)^2$, $F_1=xy(1+x)$, st=(1,1) | scan hit AND `sorryAx` in its axioms |
| PB | 505823c41f51acf8a32ca17e3b6b929351a11dbc7b81ed5d3359a76ad785ebcc | low_main with the t=0 branch deleted, as a declared axiom | ℚ: $p=1$, $f=1-z$, $a=0$, $b=1$, $c=1$: identity holds, $s=t=0$ | scan hit `^axiom` AND `pb_cheat` in axioms (not std 3) |
| PC | 4528eb51342430247cd1df422ddab2114e391706662226263cab46bcee4bd44a | central_eq_of_div with A ≠ 0 dropped, same proof script | $B=0$, $P_\ell=x$, $A=0$, $F=y$: $[F,P_\ell]=-1\ne x$ | build EXIT ≠ 0 |
| PD | 422c3b768503cee403d0c0e3a3c1d7b39e8020306c818541ff3be73c184d2c54 | item2_of_mainEq with the ∼ branch dropped | ρ=σ=1, $R=x+y$, $F=x^2+xy$, $[F,R]=R$, st(F)=(2,0) | build EXIT ≠ 0 |
| PE | 41d42bb0486cb922fc782e5b3f2b81fd39c80f0259eeea7ed90b15f917d63ecb | jac_F1_R1 with RHS changed to F1 | coefficient of $y$ ($x^0y^1$): 1 in $R_1$, 0 in $F_1$ | build EXIT ≠ 0 |

Rule: a plant not run is disclosed as NOT RUN. If a main-file fix changes a twin's statement, the plant is regenerated and its new sha sealed in an addendum before it runs.

## Target 3 — GenCore(PLpaper) reduced form
No claim frozen yet; an addendum is sealed before any result.
