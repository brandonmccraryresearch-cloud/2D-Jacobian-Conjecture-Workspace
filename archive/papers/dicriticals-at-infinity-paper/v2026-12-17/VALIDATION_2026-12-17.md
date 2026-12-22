# Validation of the December 17, 2026 edition: waves 54–64 additions

**Validator:** a separate subagent that did not write the text. It is the same model as the writer, so the independence level is **I1**. The check was run on 2026-12-17 at about 04:25Z.
**What was validated:** every line added or changed in `checks/paper_dec17.diff`, from the old edition `v2026-11-25/combined_paper_2026-11-25.tex` to the new edition `v2026-12-17/combined_paper_2026-12-17.tex`. Line numbers below refer to the new `.tex`.
**Authority used:** only the record. That is `theorem-r-campaign/CAMPAIGN_PLAN.md` §60–§70 and the files under `legs/W54-COORD … W65-COORD`, plus `legs/W64-VERIFIER/VERIFIER3_ENGINE_S_TERM.md`, `legs/W59-01-a/REPORT*.md`, `legs/W60-01-a/REPORT.md`, `legs/W55-P2-MAIN-a/DECIDER_AUDIT.md` and the duet export `BRACKET_SYSTEM_DEFINITIONS.md`, for the slot-model constants. Memory was not used as evidence.

**Record hashes recomputed by the validator** with `sha256sum`. All four prefixes quoted in the paper match:
- `ADJUDICATION_W64.md` b464fdf7…6d37
- `fp/FP_REVIEW.md` acb5716d…0b88
- `RECORD_FIXES_W64.md` 56eb08a1…79e0
- `VERIFIER3_ENGINE_S_TERM.md` 1948613c…48bd

**Formulas recomputed** in SymPy, in the env `jacobian-conjecture-2d`, threads 1, script `/tmp/v.py`, exit 0. All of the following hold:
- the factorised $c_7$, which vanishes on the stratum;
- the $[w^6]N_8$ factorisation, which equals the 6-term expansion;
- the identity on $\mathcal A$, giving $(f_3-18de_0)^2/486$;
- roots $f_3/18\pm i\sqrt6/2$ with discriminant $-629856$;
- opposite-sign roots $f_3/18\pm\sqrt6/2$;
- $L_1(L_1+18X)=48600\,[w^6]N_8$, with header discriminant $10497600(X^2-600)$;
- the off-$\mathcal A$ points $(7,0,-157/36)$ and $(7,0,-67/36)$, both giving $-1$;
- $6B_0B_1\cdot\tfrac13w^{-2}=\tfrac83w^5$;
- $\Delta_\infty(F_0)$ expansion $=(t-1)\Phi_4\Phi_8\Phi_{12}$;
- $\Phi_6=t^2-t+1$.

The writer's `check_waves5464.py` was also run: exit 0, `FAILS: []`. It is **not** used as evidence for faithfulness to the record.

**Plant self-test.** Take the claim "the $c_7$ zero locus is an irreducible quadric".
- The record (§64; W58 ADJUDICATION, L-58-01) says the corrected $c_7$ factors as $-(3f_2-5)(36f_2-27ga_2-40)/378$, and SymPy confirms two linear factors. The claim would be marked **WRONG**.
- The withdrawn wave-57 formula *is* an irreducible quadric over $\mathbb Q$ (SymPy `factor_list`) and is not equal to the corrected one. A text that cited it as evidence would violate hard rule 3.
- The paper mentions it only as withdrawn (L3681, L3687, L3963(ii)). That is allowed.

## Counts

| Verdict | Count |
|---|---|
| SUPPORTED | 170 |
| UNSUPPORTED | 4 |
| WRONG | 6 |
| OVERSTATED | 3 |
| **Total atomic claims** | **183** |

## Non-SUPPORTED items, with fixes

| # | Line | Claim | Verdict | Record | Fix |
|---|---|---|---|---|---|
| N1 | 298 (abstract) | "one necessary depth-8 condition has no real or rational point on $\mathcal A$; this is not an elimination over $\mathbb C$" | OVERSTATED (hard rule 4: scope dropped) | RECORD_FIXES_W64 W64-C8; §70 ("in the filed capped ansatz/gauge … only 'no rational point' sign-robust; gauge WLOG unproved") | After "on $\mathcal A$" insert "in the filed capped ansatz and gauge (only 'no rational point' is robust to the sign convention, and that sign and gauge may be fixed without loss of generality is unproved)". |
| N2 | 3629 | "the shared computational engine used for the depth-8 and depth-9 computations of waves 59–64" | UNSUPPORTED (as worded) | VERIFIER3 §1: engine63 lineage starts at `W60-01-a/code/engine.py`; the wave-59 depth-8 check used the same $S$-free rule (`depth56_sympy.py` docstring), not that engine. L3725 itself says "from wave 60 on". | "the shared computational engine of waves 60–64 (and the wave-59 depth-8 check, which used the same $S$-free rule) omits …". |
| N3 | 3633 | W54 review record path `fp/FP_REVIEW.md` | UNSUPPORTED (path) | §60 records table; the file exists at `legs/W54-COORD/FP_REVIEW.md`. There is no `fp/` subdirectory for wave 54. | Replace with `legs/W54-COORD/FP\_REVIEW.md`. |
| N4 | 3707 | "A cubic in the wave-59 record was also corrected: the preparer's form of $c_6$ differed from the true one by $(4/567)\,uv$." | UNSUPPORTED | Not found in any W58–W60 `.md` record: ADJUDICATION, STATE, FP_REVIEW, ASSUMPTIONS, W59-01-a REPORT*, CAMPAIGN_PLAN §65, W59-C1..C8. The record has only $c_6=-4u^3/9261+uv/1134+v^2/7776$ (W59 ADJ l.92; W59-01-a REPORT l.152). "4/567" appears only in JSON/row files (W64 fp streamA, W65-B-PLANT), and the validator did not establish that any of them is this correction. | Delete the sentence, or cite the exact record file and line. If kept, state the source and its grade (it would be outside W59-C1..C8). |
| N5 | 3711 | Fork-B census probe "with $515$ classes and no finite $Q$ among them" | WRONG | §67 L-61-05: "39.424M nodes / 2,700 s, 547 classes partial, finite-$Q=0$ of 515". §68: "515 + 32 census certificates", i.e. 515 objects plus 32 exclusions. | "… exceeded its cap at $39.424$ million nodes ($2{,}700$\,s), with $547$ classes (partial) and no finite $Q$ among the $515$ census objects …". |
| N6 | 3715 | W62: "Negative rows are fiber-decided: $(\lambda,e)$ is gauge-unidentifiable from $H$ alone, and four candidate quantities depend on the fiber at the exhibited point" is stated unmarked. The marking sentence lists only the counting ledger, IND-R non-vacuity, composed ceiling and $3f_3+2$ pivot. | WRONG (hard rule 4; also breaks the section's own promise at L3629 to mark each affected result where it first appears) | DEPENDENCY row 24 is fully INCOMPLETE-EVIDENCE: "the 17-equation fiber, tangent dimension 4, fiber-dependence of four quantities" (ADJUDICATION_W64 §6; CLOSE_REPORT_W64 §3). | Add "the 17-equation fiber and the fiber-dependence of the four quantities" to the list in the last sentence of the W62 paragraph. |
| N7 | 3717 | W63: "The depth-7 absorbability clause is the only non-generic IND-R content … with $\mathrm{Fitt}=D_0^2(f_0,ga_0)$" is stated unmarked. Only "depths 8 and 9 counting-forced" is marked. | WRONG (hard rule 4) | ADJUDICATION_W64 §6 and CLOSE_REPORT_W64 §3: rows 28–30 are fully INCOMPLETE-EVIDENCE at header level ("depth-7 absorbability the only non-generic content"; the S7-banked pair includes $N_8[w^6]$, and only the Known_7 half is unaffected; $\mathrm{Fitt}=D_0^2$). W64-C10 convention: "depth-7 absorbable" must say which sense. | After the sentence add: "(this is the wave-63 sense of depth-7 absorbability, which includes the row $N_8[w^6]$; after wave 64 it, and $\mathrm{Fitt}=D_0^2$, are filed-engine statements only, the $\mathrm{Known}_7$ half being unaffected)". |
| N8 | 3735 | "$B_8'=B_8+\tfrac13w^{-2}$ adds $-6B_0B_1\cdot\tfrac13w^{-2}=-\tfrac83w^5$ to $[t^9]B^3$" | WRONG (sign of wording). The same slip is in VERIFIER3 §2. The net $-\tfrac23w^5$ is right. | Recomputed: the $B_8$-dependence of $[t^9]B_{<9}^3$ is $6B_0B_1B_8$, so the shift *adds* $+\tfrac83w^5$ to $[t^9]B^3_{<9}$, i.e. it contributes $-\tfrac83w^5$ to $3w^8B_9$ ($=N_9+S_1$). | "… adds $6B_0B_1\cdot\tfrac13w^{-2}=\tfrac83w^5$ to $[t^9]B_{<9}^3$, hence $-\tfrac83w^5$ to $3w^8B_9$, and $S_1$ adds $+2w^5$, for a net $-\tfrac23w^5$." |
| N9 | 3754 | "Partially affected: named parts of nine further rows" | WRONG (count) | CLOSE_REPORT_W64 §3 names eight rows: 12, 17, 21, 31, 35, 36, 40, 57. Row 19 is handled separately ("holds a fortiori"). The table's PARTIAL column is 11 (W64-C10). | "named parts of eight further rows (12, 17, 21, 31, 35, 36, 40, 57), including …". |
| N10 | 3755 | The weight-LP kill is listed under "Unaffected" | OVERSTATED | CLOSE_REPORT_W64 §3 and ADJUDICATION_W64 §6 list row 19 under partially affected: "holds a fortiori … re-certification is bookkeeping (65-D)"; W64-C10: "holds (a fortiori), re-cert owed". | Move it out of "Unaffected": "the weight-LP kill holds \emph{a fortiori}; its re-certification on the corrected targets is owed (65-D)". |
| N11 | 3905 (Table 5464, second half) | Row "IND-R restatement; depth-7 the only non-generic content; mechanism slot dropped, waves 62–63", grade "C/I1; depth 8–9 parts filed-engine only" | WRONG (hard rule 4) | Same as N7, plus row 22 (IND-R non-vacuity) fully INCOMPLETE-EVIDENCE. The mechanism-slot DROP is unaffected (CLOSE_REPORT_W64 §3, "procedural"). | Grade cell: "slot DROP C/I1 (procedural); depth-7 isolation (W63 sense), Fitt, IND-R non-vacuity: \stopen{incomplete} at header level (filed engine)". |
| N12 | 3909 (Table) | "Co-Scientist $B_9$ re-derivation — B/I1 at most; not independent" | OVERSTATED (filed-engine scope missing; hard rule 4) | ADJUDICATION_W64 §5 row "Outside rows 41–45": partially or fully INCOMPLETE-EVIDENCE; L3767 says so in prose. | Grade cell: "B/I1 at most, filed-engine scope (W64-C1); not independent". |
| N13 | 3963 (App. B) | "The full list … is in `CHANGES.md`, distributed with the source." | UNSUPPORTED | No `CHANGES.md` exists in `v2026-12-17/` or its parent. `CHANGELOG.md` exists. | Replace with `CHANGELOG.md`, or create `CHANGES.md`. |

These are 13 items. In the counts table, N2, N3, N4 and N13 are UNSUPPORTED; N5, N6, N7, N8, N9 and N11 are WRONG; N1, N10 and N12 are OVERSTATED.

## Full claim table (SUPPORTED items)

The record abbreviations used below:
- **CP** = CAMPAIGN_PLAN.md
- **ADJn** = legs/Wn-COORD/ADJUDICATION*.md
- **CRn** = close/CLOSE_REPORT_Wn.md
- **RF64** = RECORD_FIXES_W64.md
- **V3** = VERIFIER3_ENGINE_S_TERM.md
- **DEP** = DEPENDENCY_DEPTH8_W60_64.md

| Line | Claim | Verdict | Record |
|---|---|---|---|
| 291 | Edition dates (Nov 4, Nov 22, Nov 25 revisions; this edition Dec 17) | SUPPORTED | Old \date line; this edition |
| 298 | Waves 54–64, December 10–16 | SUPPORTED | CP §60 header (launched 12-10) to §70 (closed 12-16) |
| 298 | New scratch kernel theorems, among them the repaired $\kappa(6),\kappa(7),\kappa(8)$ theorem with a non-vacuousness witness, replacing S5 | SUPPORTED | CP §61 P2; ADJ55 l.50 |
| 298 | Depth-5 coefficient correction: zero locus is two lines, not a quadric | SUPPORTED | CP §64 L-58-01 |
| 298 | Residual problem at $(3,4,4)$ through depth 7 | SUPPORTED | CP §65; CR64 §3 |
| 298 | Engine at depths 8/9 omitted a term; every result of waves 59–64 at those depths withdrawn to an engine statement, including "$\mathcal A$ survives through depth 9" | SUPPORTED | CP §70 headline |
| 298 | Theorem R remains open | SUPPORTED | CP §70 |
| 3083 | Eleven waves closed Dec 10–16 (54–64) | SUPPORTED | CP §60–§70 |
| 3083 | W64-C1 and reclassification of every depth-≥8 result; wave 65 in progress | SUPPORTED | CP §70; W65 STATE l.1 |
| 3520 | Repaired statement with witness proved in wave 55; a different theorem; the withdrawn one is not used | SUPPORTED | CP §61 ("repaired S5, NOT the withdrawn kappa8_leak_value_354") |
| 3627 | All computation local, limited-compute rules (one heavy job, 4 GiB cap, threads 1, resumable chunks) | SUPPORTED | CP §60, §62 ("Local-only compute under LOCAL_COMPUTE_RULES.md") |
| 3627 | Every grade I1 unless stated; same model and environment | SUPPORTED | CP §60 "Settled (all I1)" and every later § |
| 3627 | Outside collaborators: audited claim by claim, I1 at most, move no grade | SUPPORTED | CP §69 "Collaborator inputs"; METH-W62 |
| 3627 | Nothing proves Theorem R/JC(2)/HardCore 1; nothing excludes $(72,108)$ beyond the conditional elimination of Parts I–II | SUPPORTED | CP §60–§70 "Still open"; hard rule 2 respected |
| 3629 | From wave 56: revised method adopted Dec 11 (lead, proposer per branch, machine checker, spot-checking verifier, grader, dissent with gate power, pattern-seeker dispositions, FP review, methodologist who cannot edit the record) | SUPPORTED | CP §62 Numbering; AGENTS.md overhaul |
| 3629 | Abstention permitted; at most ten named checks | SUPPORTED | CP §62 (cap 5 at launch, raised to 10 the same day) |
| 3629 | W64-C1: engine omits a term; drop-≥8 results quotable only as filed-engine statements, incomplete at header level | SUPPORTED | CP §70; RF64 C1 |
| 3633 | W54: about 00:25Z–14:45Z Dec 10; 10 lanes; EXPs frozen 00:25:10Z | SUPPORTED | CP §60 |
| 3633 | 14 propositions (11 registered / 1 killed as blocker / 2 parked); 7 restarts | SUPPORTED | CP §60 |
| 3633 | 9/10 packets pass all three gates; P2 fails on three known reasons | SUPPORTED | CP §60 Close |
| 3633 | ADJUDICATION rulings 1–12, corrections C1–C8 | SUPPORTED | CP §60 records table |
| 3635 | `chi3_R47` with patched `chi3_X1`, module W54P2.Chi3, 4K/I1 scratch, module only; chain rebuild not done | SUPPORTED | CP §60 P2; ADJ54 l.53 |
| 3635 | S-1b: only formal solution $\sigma\equiv0$ (max-ratio lemma, models $X_j,Y_m$, resultant) | SUPPORTED | ADJ54 l.20 |
| 3635 | Closed forms B/I1 at checked $m$ (FLINT $m\le80$, Singular $m\le6$), C/I1 all $m$; locus C/I1 case | SUPPORTED | ADJ54 l.20, l.35 |
| 3635 | Narrowed not closed; three hand lemmas, faithfulness, inherited $v^{-2}$ edge | SUPPORTED | CP §60; ADJ54 l.36 |
| 3635 | H-4b: $h_1=0,h_0\ne0$ excluded B/I1 case; $\lambda=0$ loci inadmissible (C/I1); with W53 NZ, RED-LIN-A excluded on every admissible branch, C/I1, scope $D=1$, $(2,3)$, HTWIST 1 | SUPPORTED | ADJ54 l.22, l.46–47 |
| 3635 | H-1b: $g_5\notin\sqrt{J_5}$ over $\mathbb Q$ via exact point over $\mathbb Q(\sqrt{-6})$ with $g_5=4$, SymPy+Singular, B/I1; $\delta^3\notin\sqrt{J_{10}}$ B/I1 | SUPPORTED | ADJ54 l.25, l.87–89 |
| 3635 | H-3b rank 19/37 B/I1 | SUPPORTED | ADJ54 l.23 |
| 3635 | S-2b binomial closed form dead; $\Phi_{\rm MS}(1,0)\ne0$, MS 9..14, B/I1 slice | SUPPORTED | CP §60 |
| 3635 | TOPO kernel control refuted at index ≤4 (C/I1), correcting W45/53 | SUPPORTED | CP §60; ADJ54 l.103 |
| 3635 | RD $d_{\min}=3$ (total degree 5) mod $\{1000117, 999983\}$, two tools, B/I1 slice; INT-1 dim 0, 14 points | SUPPORTED | ADJ54 l.28, W54-C4 |
| 3635 | G-E5 open | SUPPORTED | CP §60 |
| 3635 | FP 33 candidates (7/14/12), plant caught | SUPPORTED | CP §60 |
| 3639 | W55 about 16:58Z Dec 10 to about 03:50Z Dec 11; 10 lanes; 245 rows; 25 propositions (23/2); 3 restarts; no verdict on a killed job | SUPPORTED | CP §61 |
| 3639 | ADJ rulings 1–10, C1–C10 | SUPPORTED | CP §61 |
| 3643 | AM-W54-CR3 witness rule | SUPPORTED | CP §61 |
| 3643–3645 | `kappa678_repaired` + witness in W55P2.S5; values $-106523/6561$, $-59143/6561$, $-5276/729$ | SUPPORTED | W55-P2-MAIN-a DECIDER_AUDIT l.56; REPORT l.27–28 |
| 3647 | Five $\chi_3$ helpers in W55P2.Main; 4K/I1 scratch | SUPPORTED | ADJ55 l.50 |
| 3647 | Chain rebuilt: rc 0, no sorry, three axioms; leanchecker 0 on 16 modules + S5; NEG and tamper rc 1 | SUPPORTED | CP §61 |
| 3647 | Proof-only patch (three tactic lines in Main, import + heartbeats in S5) | SUPPORTED | CP §61 ("Main: +map_one ×2, +pow_one; S5: +IntervalCases import, +maxHeartbeats") |
| 3647 | IND kill fired; predicted form refuted; difference $(b^2-1)(2abt+b^2t^2+2)$ (W55-C5) | SUPPORTED | CP §61 |
| 3651 | S-1b eliminated at C/I1 conditional; H-4b decisive condition met at C/I1; H-1b $D_4,D_6,D_7,D_{10}$ B/I1, $\lambda=0$ empty in two tools | SUPPORTED | CP §61 |
| 3653 | $\Delta_\infty(F_0)$ formula; lassos $r=0.8$, $5$; Fox + Burau | SUPPORTED | CP §61; SymPy recheck |
| 3655 | Census index 5: 21 classes, 14 objects, $Q$ infinite; controls corrected (W55-C4) | SUPPORTED | CP §61 |
| 3655 | S-2b (d1) fires B/I1 slice, (d2) not, (d3) undecided; gaps A and B (W55-C10) | SUPPORTED | CP §61 |
| 3655 | CERT `h1afs1_cert` 4K/I1 scratch; six leaves + Elim capped C/I1 (W55-C6) | SUPPORTED | CP §61 |
| 3655 | G-E5 $p=7$ priced out; msolve record error W55-C9 | SUPPORTED | CP §61 |
| 3655 | FP 35 (7/27/1), plant caught | SUPPORTED | CP §61 |
| 3659 | W56 about 20:05Z–21:36Z Dec 11; first under revised method; 13/13 packets, 92 rows | SUPPORTED | CP §62 |
| 3659 | Records ADJ (C1–C16), fp/FP_REVIEW, close/METHODOLOGIST_LOG | SUPPORTED | CP §62 (C16 added by lead) |
| 3661 | Seven modules 4K/I1 scratch (listed); `h1afs1_cert` re-confirmed | SUPPORTED | CP §62 CERT-L13 |
| 3661 | $D_5$ staging elaboration C/I1; no $D_{10}$ point over a quadratic field ($\deg m=6$) | SUPPORTED | CP §62 |
| 3661 | Tamper test struck (W56-C4): flipped file not found; single-byte flip passes leanchecker; not cited; seven grades stand | SUPPORTED | CP §62 (hard rule 3 respected) |
| 3663 | Spine NO both legs C/I1; remainder JC(2)-strength | SUPPORTED | CP §62 |
| 3663 | P2 corrected depth-4 identity fails, $v\in\{-4..4\}$, gaps $-8/+10$ at $b=-1,t=3,a=\sqrt2$, two tools; P2-FINISH killed | SUPPORTED | CP §62 |
| 3663 | O1 nothing (five candidates, C/I1); search space written, no search | SUPPORTED | CP §62 |
| 3663 | T1B parked, third failure, rank 23 nullity 0 | SUPPORTED | CP §62 |
| 3663 | TOPO index 6 (104/76/no finite $Q$), index 7 priced out | SUPPORTED | CP §62 |
| 3663 | FP 21 (3/18); RESIDUAL-DEPTH3 reduction; one hand, I1, no plant | SUPPORTED (nit: record says "given satisfiable row data through $M-2$") | CP §62 |
| 3669–3673 | Residual setup: $(3,4,4)$, $\lambda=\mu=\kappa=1$, $P,Q,S$ expansions, $S_0=w^6$, $S_1=2w^5$, $\{P,S\}=acQ^{a-1}x^{-2}$, $c=2$ | SUPPORTED | V3 §1 header lines; BRACKET_SYSTEM_DEFINITIONS l.39–47; W57-RESIDUAL-01-a REPORT l.75–77 |
| 3673 | rowpkg2: seven free parameters $f_0,f_2..f_7$, $f_1=0$ forced | SUPPORTED | CP §63 W57-C12 |
| 3675 | Equation (header) row by row; $S$ enters at drop $8=ab-M$ | SUPPORTED | V3 §1 "Grading"; RF64 C1 |
| 3677 | $3w^8B_k=N_k+S_{k-8}$; polynomial iff $[w^{0..7}]$ vanish | SUPPORTED | V3 §2 |
| 3677 | Capped ansatz $A_4,A_5,A_6$; $A_7..A_9$ deg ≤3; scoped | SUPPORTED | V3 §2 shared input |
| 3681 | W57 about 21:49Z Dec 11 to 06:00Z Dec 12; 12/12; C1–C14 | SUPPORTED | CP §63 |
| 3681 | Residual bound 3; depth-4 evidence; no first failing depth; independence; depth-by-depth | SUPPORTED | CP §63 L-57-01/11 |
| 3681 | $D_5$ replay rc 0, no 4K (staging axioms unevidenced); no new kernel theorem | SUPPORTED | CP §63 |
| 3681 | W57-C3 exit 1 filed as 0 | SUPPORTED | CP §63 |
| 3681 | FP 35 (11/15/9), no plant; proposed $c_7$ formula wrong, withdrawn | SUPPORTED | CP §63, §64 |
| 3685 | W58 about 06:05Z–15:16Z Dec 12; 10/10 filed; C1–C8 | SUPPORTED | CP §64 |
| 3687–3695 | Corrected $c_7$; two-tool + verifier; locus $L_1\cup L_2$, not a quadric; generic $11/189$, witness $-100/189$; scope $(3,4,4)$; C/I1 | SUPPORTED | CP §64 L-58-01; SymPy factor check |
| 3695 | Every member extends through depth 4 at rungs $(9,3)$, $(0,12)$, char 0; $A_4=0$ absorbed; depth 5 decided by $c_7$ | SUPPORTED | CP §64 L-58-05 |
| 3697 | D5Point 4K/I1 scratch: unconditional existential, $s^2=-6$, five identities, axioms, replay + negative control; binding scope and named holes; closure not clean; staged vanishings outside | SUPPORTED | CP §64 L-58-02 |
| 3697 | Proof-term flip rejected (C/I1, single safe named theorems) | SUPPORTED | CP §64 L-58-07 |
| 3697 | Export 42,618,516 bytes, 10,333 declarations | SUPPORTED | CP §64 L-58-08 |
| 3697 | Index-7 census 144/144, 130 objects, 14 excluded, Gap 1 index 7 only | SUPPORTED | CP §64 L-58-12 |
| 3697 | FP 45 (38/7); set W59 design | SUPPORTED | CP §64 |
| 3701 | W59–61 Dec 12 about 15:16Z to Dec 13 about 16:30Z; C1–C8/C1–C8/C1–C6; FP 53/49/52; every lane ≤C/I1 | SUPPORTED | CP §65–§67 |
| 3703 | Depth 5 vacuous beyond $c_7=0$; $c_6$ cuts $L_1,L_2$ to $(5/3,20/27)$, neither eliminated | SUPPORTED | CP §65; ADJ59 l.85–100 |
| 3705–3707 | $\mathcal A\cup\mathcal B$, dim 12 each, meet in 11; corner slice excluded; depth 7 absorbable (W59 sense); drops ≤7 confirmed by W64 re-derivation; C/I1 | SUPPORTED | CP §65; CR64 §3; RF64 C10 convention |
| 3709 | Drops ≥8 list (W59 $B_8$; W60 $\Delta_8^{\mathcal A}$, $\mathcal B$ cut, $\Delta_8^{\mathcal B}=(f_0X^2/25,X^4/625)$, $[w^6]N_9$; W61 $\Delta_9^{\mathcal A}$, $N_{10}$) filed-engine, INCOMPLETE; $N_{10}$ false at header (W64-C9) | SUPPORTED | CP §66–§67; ADJ64 §6; RF64 C9; W60-01-a REPORT l.96 |
| 3709 | W61 procedural depth-chasing decision stands as process | SUPPORTED | CR64 §3 |
| 3711 | W59 CERT band 1, nanoda 0.4.19 + con-ron, $D_5$ keeps 4K/I1 scratch composed scope, licensed sentence; T1B rank 124 at frozen $P'$; index 8 infeasible | SUPPORTED | CP §65 |
| 3711 | W60: negative rows unstatable (three definitions); T1B squared-factor family; census stopped by rule; MET-as-policy blocked | SUPPORTED | CP §66 |
| 3711 | W61: negative rows underdetermined, four directions, $D_2=40/9$; policy successor parked; CERT retired, exporter unmeasured, no new 4K; 39.424M nodes, stopped by measurement | SUPPORTED (except class count, N5) | CP §67 |
| 3715 | W62 launched about 16:33Z Dec 13, adjudicated the same day, closed about 07:50Z Dec 16; FP compiled about 22:31Z; about 57 h; watchdog; owned failure | SUPPORTED | CP §68 |
| 3715 | Records C1–C5; FP 45 (25/20), not plant-validated | SUPPORTED | CP §68 |
| 3715 | LP infeasible, $w(f_3)=w(ga_3)=0$ at depth 7; clause-(i) 0 at 7/8/9; IND-R stands | SUPPORTED | CP §68 L-62-01 |
| 3715 | Census 515 + 32 agree in aggregate, scope only; w62-1 adopted on tested domain (10/288) | SUPPORTED | CP §68 |
| 3715 | Counting ledger, IND-R non-vacuity, composed ceiling, $3f_3+2$ pivot filed-engine only; LP kill a fortiori | SUPPORTED | CR64 §3; RF64 C10 |
| 3717 | W63 from about 11:14Z Dec 16; records; FP 18 (6/12), plant 3/3 | SUPPORTED | CP §69 |
| 3717 | Control 0/50; depths 8/9 counting-forced marked as filed-engine; mechanism slot dropped permanently, IND-R mechanism-free | SUPPORTED | CP §69 |
| 3717 | 26 flips in filed 17-equation system ($H_5$ 11/12, $H_6$ 12/12, $S_{-1}$ 3); $H$-built cuts barred; held-out 356/950 | SUPPORTED | CP §69 |
| 3717 | W63-C1 (9/12→7/12), W63-C2 | SUPPORTED | CP §69; RECORD_FIXES_W63 |
| 3717 | Sharpest survival: engine/header risk; no check built; wave 64 found the defect | SUPPORTED | CP §69; CR64 §2 item 5 |
| 3721 | W64 launched 15:07Z, adjudicated about 18:19Z, reviewed about 18:45Z, closed about 19:05Z | SUPPORTED | CP §70 |
| 3721 | Four hash prefixes | SUPPORTED | Recomputed sha256 |
| 3725 | engine63.py 22e4435c…; 8 files under legs/ + 2 in export; variants 351e3e87…, 4c9b9be8… | SUPPORTED | RF64 C7; V3 §1 |
| 3727–3729 | Engine $N_k$, $B_k=N_k/3w^8$, $k\le9$; correct $k\le7$, wrong at 8,9 | SUPPORTED | V3 §1 |
| 3729 | $S_0,S_1$ used only on bracket side; hybrid ($c=0$ $Q$-rows, $c=2$ bracket) (W64-C7) | SUPPORTED | RF64 C7 |
| 3729 | inventory9_fractions.py, fiber62.py omit $S_2$ | SUPPORTED | RF64 C9 |
| 3731 | Co-Scientist 11:49 CST, duet $B_8$ 08:34 CST, three separated hands | SUPPORTED | RF64 C1; CP §70 |
| 3731 | 45 symbols symbolic; SymPy 1.14.0 binomial series; Singular 4.4.1 recursion; both exit 0, agree | SUPPORTED | V3 §2 |
| 3731 | 117/117; $B_k$ agree $k\le7$ | SUPPORTED | V3 §3 |
| 3733 | $3w^8\Delta B_8=w^6$, $3w^8\Delta B_9=-\tfrac23w^5$ | SUPPORTED | V3 §2 table |
| 3735 | $[w^6]N_8=-1$ vs 0; $[w^5]N_9=\tfrac23$; $\mathrm{Known}_8$ shift $4w^2$ | SUPPORTED | V3 §2, §4 |
| 3737–3739 | Stratum factorisation /48600; on $\mathcal A$, $(f_3-18de_0)^2/486$ | SUPPORTED | V3 §2; SymPy |
| 3739 | Drops 1–7 re-derived engine-free, 21/21, two tools | SUPPORTED | FP64 l.28; CR64 l.45 |
| 3743–3747 | Row $=-1$; no real/rational solution; complex roots; discriminant $-629856$; SymPy 1.14.0 | SUPPORTED | RF64 C8; SymPy |
| 3747 | W64-C8 wording; necessary-condition reasoning; not over $\mathbb C$; opposite sign real irrational roots; only "no rational" robust; gauge WLOG unproved | SUPPORTED | RF64 C8 |
| 3747 | Off-$\mathcal A$ points $(7,0)$, $de_0\in\{-157/36,-67/36\}$ fail $B_7$; not survivors; C/I1 | SUPPORTED | RF64 C1, C8; SymPy |
| 3751 | 58 rows, YES 24 / PARTIAL 11 / NO 23, plus FP/METH block; licence change only | SUPPORTED | RF64 C10; CR64 §3 |
| 3753 | Full-INCOMPLETE list (W59, W60, W61 incl. $N_{10}$/$f_0=0$, W62 ledger/non-vacuity/17-eq fiber/ceiling/pivot, W63 items, 26 flips, FP items) | SUPPORTED | CR64 §3 |
| 3754 | Clause-(i) at depth 9 recount owed | SUPPORTED | RF64 C10 row 21 |
| 3755 | Unaffected: W58 incl. $c_7$; W59 through depth 7; census/CERT/grammar; procedural; depth-7 convention | SUPPORTED (except LP kill, N10) | CR64 §3 |
| 3757 | "$\mathcal A$ survives through depth 9" withdrawn; filed hybrid only; near-tautology (cube family = $S=0$ solution) | SUPPORTED | CR64 §3, §2 item 5 |
| 3757 | Corrected-engine preview D/I1, one hand, not record | SUPPORTED | RF64 C8; CR64 §2 item 4 |
| 3761 | 64-A INCOMPLETE, unaffected half C/I1 incl. $5400\,\mathrm{Res}=\mathcal E$ and witness 300/300 | SUPPORTED | CR64 l.28 |
| 3761 | 64-B INCOMPLETE, reason refuted at drop 8 (W64-C2); 64-C band 3 mixed (C5, C11); 64-D/F band 2 unscored; 64-E dropped | SUPPORTED | ADJ64 l.104–108; CP §70 |
| 3761 | C1–C13 one-line descriptions, incl. C7 copy count "(10, not 9)" | SUPPORTED | RF64 (C7: total 10; C1 implied 9) |
| 3761 | H65-1: inside computation gate; field list; 65-A/65-B row-for-row through drop 10 + checker-held plant; default permanent at w65 close | SUPPORTED | CR64 §4 |
| 3761 | header_engine_equiv.py self-test 7/7; engine63 passes 1–7, fails 8–9; required before freeze | SUPPORTED | METH64 l.84, 105; CP §70 |
| 3761 | FP 20 (11/9), four plants caught | SUPPORTED | CP §70 |
| 3763 | Ceiling after wave 64 | SUPPORTED | CR64 §3; RF64 C8 |
| 3767 | Duet filing a restatement (polynomiality + bracket halves, syzygy untouched), wording/K-tests only, unaudited | SUPPORTED | CP §69; hard rule 5 |
| 3767 | Co-Scientist audited, B/I1 at most, not independent (definitions stated $[w^6]N_9=XQ/60+X^3/2000$); 1C bracket half only, axis-2 fail, inadmissible | SUPPORTED | CP §69 |
| 3767 | Both inherit filed-engine scope; both credited with outside catch; same $S$-free rule, so not independent | SUPPORTED | ADJ64 §5; FP64 l.103 (C19) |
| 3771 | W65 frozen/launched about 22:32Z Dec 16; lane roles 65-A (per field), 65-B, 65-D, conditional 65-C/65-F | SUPPORTED | W65 STATE l.1, l.8; CP §70 feed; CR64 IOU table |
| 3771 | At about 04:00Z Dec 17: lane reports filed, not adjudicated/reviewed/closed; nothing quoted; H65-1 not opened | SUPPORTED | W65 STATE l.42–49 (last heartbeat 01:56Z; verifier: "H65-1 does NOT open for c-general wording"; no adjudication entry) |
| 3781 | Figure caption: not redrawn for waves 54–64 | SUPPORTED | (editorial; true of the figure) |
| 3789 | Table 5464 adds waves 54–64 results with post-reclassification status | SUPPORTED | — |
| 3791 | Status paragraph: through drop 7 correct; survival on $\mathcal A\cup\mathcal B$ at stratum C/I1; drop ≥8 filed-engine only; one row no real/rational in filed gauge; nothing eliminated over $\mathbb C$ | SUPPORTED | CR64 §3; RF64 C8 |
| 3791 | Seventh sharpest problem (six precede at L3787); depths 8–10 over $\mathbb{Q},\mathbb{R},\mathbb{C}$, two drivers, sign/gauge; wave 65 computing | SUPPORTED | CR64 IOU 1–2; RF64 C8 (65-F) |
| 3873–3887 | Table first-half rows (chi3_R47; S-1b; H-4b; H-1b; kappa678; IND refuted; H-1b cells; TOPO; CERT modules; spine; P2 killed; bound 3; $c_7$; D5Point; index-7 census) | SUPPORTED (15 rows) | CP §60–§64 as above |
| 3899–3904 | Table second-half rows (depth 5–7 C/I1; drop-≥8 incomplete; $\mathcal A$-depth-9 withdrawn; $N_{10}$ false; LP kill a fortiori) | SUPPORTED (5 rows) | CR64 §3; RF64 C9 |
| 3906–3908 | Census 515+32; W64-C1 C/I1; W64-C8 row with $\mathbb C$/gauge caveats | SUPPORTED (3 rows) | CP §68, §70 |
| 3910–3912 | Duet unaudited; wave 65 not adjudicated; Theorem R/HardCore 1 open | SUPPORTED (3 rows) | CP §69, W65 STATE, §70 |
| 3913 | Caption "All grades I1" | SUPPORTED | — |
| 3963 | App. B (i)–(vii) correction list | SUPPORTED (7 items) | CP §61, §64, §62, §63, §70; RF64 |
| 3965 | New material paragraph | SUPPORTED | — |
| 3967 | Validation by a separate agent of the same model, I1; report file | SUPPORTED | This file |
| 4044 | Note on assistance: Claude Opus agent and Co-Scientist, outside work, move no grade | SUPPORTED | CP §69; METH-W62 |

**House style.** The diff contains no "the author" (grep). Math is in $...$ throughout the added lines. Hard rule 3: S5, the CERT-L13 tamper row and the wave-57 $c_7$ formula appear only as withdrawn or struck. CommutingDerivations and Keller 1939 do not appear in the added lines. Hard rule 2 is respected throughout. Hard rule 6 is respected.

**Counting convention.** Each listed row is one atomic claim, except rows marked "(n rows)" or "(n items)", which count n. The total of 183 includes the 13 non-SUPPORTED items.

## Writer's disposition of the 13 findings (2026-12-17 ~04:35Z, writer hand)
All 13 non-SUPPORTED items fixed in `combined_paper_2026-12-17.tex` as the validator proposed: N1 (abstract W64-C8 scope added), N2 (engine of waves 60–64 + W59 depth-8 check), N3 (W54 FP path), N4 (unsourced $c_6$ $(4/567)uv$ sentence deleted), N5 (547 classes partial / 515 objects), N6 (17-equation fiber + four quantities added to filed-engine list), N7 (W63 depth-7 isolation and Fitt marked filed-engine, Known_7 half unaffected), N8 (drop-9 hand check sign wording corrected; net $-\tfrac23w^5$ unchanged), N9 (eight rows, listed), N10 (weight-LP kill moved out of "unaffected"; re-certification owed, also in Table), N11 (Table grade cell), N12 (Co-Scientist row filed-engine scope), N13 (`CHANGES.md` created and shipped with the source). Rebuilt LuaLaTeX ×3: 0 errors, 0 undefined references, 0 missing characters, 0 overfull boxes, 137 pages. Not re-validated by a second validator pass after the fixes (the fixes are the validator's own wording).
