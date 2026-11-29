# W35-P43c PREREG addendum 1 (sealed on the VM BEFORE Red.lean has any build result and before any plant or gate has run)

Build-only results disclosed: Poly built EXIT 0 (run r3). Items did not yet build (r3/r4 errors fixed: unknown `coeff` identifiers). No gate and no plant has run.

## Target 3 — claims frozen (module `W35P43c.Red`)
- C8 `cor_GR` ([GGV2] Cor "[G,R]=R^i", TeX l.455–477, algebraic core): char 0, $R_0\ne0$, $q\ge1$, $m\ge2$, $\lambda,\mu\ne0$, $[L,\lambda (R_0^q)^m]=\mu R_0^s$ ⇒ $G:=(\lambda m/\mu)\,L\,R_0^{t}$, $t=(s+2)q(m-1)-s$, satisfies $[G,R_0^q]=(R_0^q)^{(s+1)(m-1)}$.
- C9 `wit_of_bp`: `BP K ρ σ st en → Wit K ρ σ st en` (char 0). `BP` = homogeneous $R_0\ne0$, $R=R_0^q$ with StEn $(st,en)$, $st\ne en$, homogeneous $L$ with the bracket-power equation (the input of Cor "[G,R]=R^i" = conclusion of Prop "existe R" + Cor "R0" + Prop "corchete que da potencia de R0").
- C10 `plbp_sub_paper`, `genCore_paper_of_bp` (CONDITIONAL on `GenCore K (PLbp K)` — an implication, NOT a discharge), `prop43_le150_bp` (CONDITIONAL, same premise).
- C11 edge test (F-605) `bp_edge_monomial`: at $(\rho,\sigma)=(1,-2)$, $R_0=x$, $q=1$, $m=2$, $L=xy$, $\lambda=-1$, $\mu=2$, $s=2$ meet every BP clause except $st\ne en$; the only StEn pair of $x$ is $st=en=(1,0)$.

## New plants (VM only, plants/W35P43cP/)
| plant | sha256 | twin | falsity witness | detector |
|---|---|---|---|---|
| PF | 34792d32df62043b0e49f63eed6438960c92dfcb911318d0b798fc19b481e5d8 | cor_GR with $m\ge2$ weakened to $m\ge1$ | ℚ: $R_0=x$, $q=m=1$, $L=-xy$, $\lambda=\mu=1$, $s=1$: $[L,x]=x$, but $G=L$ and $[G,x]=x\ne1=(x)^0$ | build EXIT ≠ 0 |
| PG | bcf9150d8f0c59abf2a8bdb374de9c9be8e709cc5ac3e74e8efe39a474f7de32 | the gate's leanchecker leg (any reported theorem) | declaration `pg_false : False` with value `True.intro` added under `debug.skipKernelTC` | scan hit `skipKernelTC` AND leanchecker on W35P43cP.PG LC_EXIT ≠ 0 (if the elaborator itself rejects the add, PG is reported as caught at build, with the log) |

PA–PE unchanged (shas in PREREG.md). Gate modules now: W35P43c.Poly, W35P43c.Items, W35P43c.Red.
