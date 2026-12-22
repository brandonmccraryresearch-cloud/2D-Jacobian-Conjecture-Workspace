# CHANGES — combined Jacobian paper, edition of 2026-12-18

Base: `dicriticals-at-infinity/paper/v2026-12-17/combined_paper_2026-12-17.tex` (branch `paper-v2026-12-17`, commit `9158670`, 137 pp.). New: `dicriticals-at-infinity/paper/v2026-12-18/combined_paper_2026-12-18.tex` (143 pp.), on branch `paper-v2026-12-18`. The 12-17 edition directory is unchanged. Full line diff: `checks/paper_dec18.diff`.

Ordered by Brandon 2026-12-18 12:39 CST: fold in the full Charbonnel insert; in all work papers, write out the arithmetic step by step first and end with the reduced form. arXiv:2612.15156 re-checked 2026-12-18 18:41 UTC: still v1 only, so the insert went in.

Grade of the new material: refutation of the proof B/I1. JC(2), Theorem R, HardCore 1 remain OPEN. No other mathematical statement changed.

## Changes, with sources

| # | Where | Change | Source |
|---|---|---|---|
| 1 | Title block | date line "revised … and December 17, 2026; this edition December 18, 2026" | — |
| 2 | Preamble | `\newtheorem*{remarkintro}{Remark}` (unnumbered remark for the unnumbered General introduction) | — |
| 3 | Abstract | one sentence: claimed proof (arXiv:2612.15156v1) invalid as written, counterexamples in App. C, refutes the proof not the statement | `jc2/AUDIT_DRAGON.md` §8 |
| 4 | General introduction, after the JC(2)/Alpöge paragraph | Remark "A claimed proof of JC(2)": the licensed full wording **verbatim** (citations added only), plus a pointer to App. C and the grade B/I1 | `~/workspace/proactivity/charbonnel-paper-insert-2026-12-18.md` "Full insert"; `AUDIT_DRAGON.md` §8 |
| 5 | NEW Appendix C `app:charbonnel` §C.1 | Prop. 3.2 counterexample, 6 steps: consistency of the branch, holomorphy, semialgebraicity, boundary values computed in polar form, hypothesis checked, $\lambda_+-\lambda_-=\sqrt2\sqrt t(1-i)\ne0$ (modulus $2\sqrt t$), no meromorphic extension (winding argument), faulty step l.732–737 | `AUDIT_DRAGON.md` §2; `jac.tex` l.567–578, 658–666, 732–737 |
| 6 | NEW §C.2 | Alpöge map; degrees (7,6,4); identities $F_2=x_2+3x_1F_1/p$, $F_3=x_1(2+q)/p^2-x_1^3F_1/p^3$; **hand derivation of $\det JF=-2$** via $F=H\circ G$, $\det JG=p^3$, $\det JH=-2/p^3$; three-point fibre checked by hand + `vdim`=3; elimination of $p$ by hand: (I),(II), remainder $Ap+B$, $R=B^2+(1+2tx_1)AB+3tx_1^2A^2=tx_1^3E$ with Table 4 (18 monomials, 11 cancel); $E$; branch coefficients $a_1..a_5$ order by order; discriminant expanded and squared factor identified; absolute irreducibility (Galois conjugates + smooth rational point + Gauss); conclusion and scope ($n=3$ only) | `AUDIT_DRAGON.md` §3; RESULT §3; new derivation of det and elimination (this edition) |
| 7 | NEW §C.3 | dependency chain Thm 10.4 (l.1708, uses 8.10(i) at l.1726) → Prop. 8.10 (l.1473) → Lemma 8.9 (l.1453–1471, uses 8.8 at l.1464) → Cor. 8.8 (l.1412, uses §3 prop at l.1433, "analogous" conditions l.1430) → Prop. 3.2 (l.662); what is and is not shown | `AUDIT_DRAGON.md` §4; `jac.tex` read directly |
| 8 | Appendix B | NEW paragraph "Changes in the edition of December 18, 2026"; "The present edition (December 17, 2026)" → "The edition of December 17, 2026" | — |
| 9 | §14.9 (wave 65) | "When this edition was assembled" → "When the December 17 edition was assembled" (stale-reference fix) | — |
| 10 | Bibliography | NEW `Charbonnel2026` (arXiv:2612.15156v1); existing `Alpoge2026` reused | arXiv abstract page |
| 11 | Note on assistance | sentence: refutation found by an AI agent, audited by a second agent (I1), numbers recomputed for this edition | — |

Not mentioned anywhere in the paper: the private note sent to Charbonnel (per the insert's guardrail).

## Checks
- `checks/check_charbonnel_insert.py` (SymPy 1.14.0): 54 checks + 4 planted false variants rejected, ALL PASS (58 PASS lines), log `checks/check_charbonnel_insert.log`. Covers every number printed in the remark and App. C, including the hand-derivation identities ($H$ partials, $\det JH$, $A$, $B$, remainder, $R=tx_1^3E$, $R$ = resultant, discriminant pieces).
- `checks/elim.sing` (Singular 4.4.1): eliminant = $E$, `factorize` single factor, $\det JF=-2$, `vdim`=3; log `checks/elim_singular.log`.
- Barred-wording scan of all added lines: none of "theorem is false", "now 108", $d\ge5$, "the author", JC(2) settled, private correspondence.
- Build: LuaLaTeX (TeX Live 2026, `jacobian-conjecture-2d` env) ×3 under the heavy flock, rc 0 each pass, 0 errors, 0 undefined references, 0 missing characters, 0 overfull boxes (one 55 pt overfull in a first draft fixed by splitting the derivative display), 6 underfull (same count as the 12-17 edition), **143 pages**.
- No separate validator pass for this edition (same-hand I1); the 12-17 validation is unchanged for the untouched text.
