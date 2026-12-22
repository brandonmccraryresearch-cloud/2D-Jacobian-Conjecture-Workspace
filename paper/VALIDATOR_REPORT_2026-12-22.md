# Validator report — combined paper, edition of December 18, 2026

Date: 2026-12-22 (CST). Checker: a separate pass by the same model that built the edition, so independence level **I1**: a separate check, not an outside one.
Object checked: `combined_paper_2026-12-18.tex` and the shipped `combined_paper_2026-12-18.pdf` (SHA-256 `9c142ab0bc1ebcb3762b5a3bb1250cfb2fbd8706908b227b313ef975569b0cda`), from branch `paper-v2026-12-18` at commit `bc72025`. On `main` these files now sit in the top-level `paper/` directory.

## Result: PASS. No text was changed.

| Check | Result |
|---|---|
| LuaLaTeX build, three passes, `-interaction=nonstopmode` (TeX Live 2026, conda env `jacobian-conjecture-2d`) | All three passes exit 0 |
| `!` errors in log | 0 |
| Undefined references / citations | 0 / 0 |
| Missing characters | 0 |
| Overfull boxes | 0 |
| Other warnings | 1: a hyperref warning, "Token not allowed in a PDF string". It only affects the bookmark text and has no effect on the printed page. |
| Page count | 143 |
| Appendix C SymPy script `checks/check_charbonnel_insert.py` | ALL PASS: 58 PASS lines, made up of 54 checks plus 4 planted false variants, each rejected. 0 FAIL. Output is byte-identical to the shipped `checks/check_charbonnel_insert.log`. |
| Appendix C Singular script `checks/elim.sing` (Singular 4.4.1) | $\det JF=-2$. The eliminant $267x_1^3t^4-108x_1^3t^3-4x_1^3t^2+16x_1^3t-18x_1t^2+4x_1-6t$ is irreducible over $\mathbb{Q}$. The fibre over $(0,2,0)$ has vector-space dimension 3. Output matches the shipped `checks/elim_singular.log`. |

The PDF rebuilt here has a different SHA-256 from the shipped PDF. The difference comes from embedded timestamps and IDs, and the page count, log and checks agree. The shipped PDF is the one kept in the repository.

The checks ran under the local compute rules: one heavy job at a time behind a lock, 1 thread, and a 4 GiB memory cap.

## Barred-wording sweep

| Pattern | Hits | Assessment |
|---|---|---|
| "the author" | 1 (l. 3369: "The authors have not been told") | Refers to the authors of a cited paper, not to us. Acceptable. |
| JC(2) or the conjecture "proved" / "settled" | 0 | Every mention states that JC(2) is open. |
| Bare "bound now 108" | 0 | Each mention of 108 is attributed to GGHV, followed by "leaving open only $(72,108)$". The abstract adds that the Part I/II eliminations exclude $(72,108)$ only on the hypothesis that GGHV Prop. 4.3 is correct and exhaustive. |
| "withdrawn" applied to Charbonnel | 0 | The paper says Charbonnel's proof is "invalid as written", grade B/I1, and that "this refutes the proof, not the statement". "Withdrawn" appears only for our own retracted claims: the two-dicritical claim, S5, and the depth-8/9 engine results. |

## Noted, not changed

- The acknowledgements (l. 4279) describe the December collaborator output as "outside work". On 2026-12-20, after this edition was frozen, the project renamed that label to PENDING AUDIT. The substance is unchanged: the output is audited claim by claim and moves no grade by itself. Any rewording belongs in the next edition. This frozen edition was not edited for it.
- Waves 65–90 and the 2026-12-19 vacuity errata are not in this edition. The erratum for `prop21_two_a_of_b` is recorded in the repository (PR #28). The vacuous wrappers do not appear in this text.

## Status the paper supports

Theorem R, JC(2) and HardCore 1 are open. The eliminations of GGHV Prop. 4.3 case (2) (branches (a),(b)) and case (1) (branch (c)) are Lean theorems with the three standard axioms. They exclude the degree pair $(72,108)$ only conditionally, because GGHV's exhaustiveness and the reduction to their normal forms are still carried premises. The claimed proof in arXiv:2612.15156v1 is refuted as written, at grade B/I1.
