# 2D Jacobian Conjecture Workspace

Research workspace of Brandon D. McCrary (ORCID [0009-0008-2804-7165](https://orcid.org/0009-0008-2804-7165)) on the planar Jacobian conjecture. It holds machine-checked proofs, exact computer-algebra computations and the papers that report them.

**In one sentence:** the conjecture is **still open**. This repository rules out specific shapes a counterexample could take, under stated assumptions. It does not prove the conjecture.

## Start here: the current paper

**[`paper/combined_paper_2026-12-18.pdf`](paper/combined_paper_2026-12-18.pdf)** is the edition of December 18, 2026, 143 pages. Its LaTeX source, figures, fonts and check scripts are in the same folder, [`paper/`](paper/). To rebuild it:

```bash
cd paper
for i in 1 2 3; do lualatex -interaction=nonstopmode combined_paper_2026-12-18.tex; done
```

What changed in this edition is in [`paper/CHANGES.md`](paper/CHANGES.md). The latest separate check of the edition is in [`paper/VALIDATOR_REPORT_2026-12-22.md`](paper/VALIDATOR_REPORT_2026-12-22.md).

## Words used below

- **Keller map:** a pair of polynomials $(P,Q)$ in two variables whose Jacobian determinant $P_xQ_y-P_yQ_x$ is a nonzero constant.
- **Planar Jacobian conjecture, JC(2):** the statement that every Keller map has a polynomial inverse. A **counterexample** would be a Keller map with no polynomial inverse.
- **GGHV:** Guccione, Guccione, Horruitiner and Valqui. Their preprint (arXiv:2204.14178, unrefereed) raises the known lower bound on the degree of a counterexample from 100 to 108, leaving open at that level only the degree pair $(72,108)$ (and its mirror $(108,72)$). For that pair the open corner of the Newton polygon is $(8,28)$, and their **Proposition 4.3** lists the shapes, called normal forms, that a counterexample there could take. The shapes split into **case (1)** and **case (2)**. This repository calls case (2) branches **(a)** and **(b)**, and case (1) branch **(c)**.
- **Lean / kernel check:** Lean 4 is a proof assistant, a program that checks every step of a proof. A **kernel-checked** theorem has passed Lean's core checker. That establishes the statement exactly as written in Lean, from the assumptions written into it, and nothing more.
- **Vacuous theorem:** a theorem whose assumptions can never all hold at once. It is "true" but says nothing. Conditional theorems here need a checked example showing their assumptions can hold (a **non-vacuousness witness**).
- **Theorem R:** the corrected statement that a Keller map has at most one dicritical divisor at infinity. A **dicritical divisor** is a curve, added at infinity, on which the curves $\lambda P+\mu Q=0$ do not all meet at one fixed point. Theorem R is equivalent to JC(2). An earlier claim of "never two" was false as worded and was withdrawn.
- **HardCore 1:** a named open core problem of the Theorem R work (see the paper's wave sections, §§13–14).
- **Grades:** every claim carries an evidence grade under Brandon McCrary's HLRE v5 method. A grade has two parts:
  - A **letter A–D** for how strong the evidence is. **A** is fully proved and checked. **B** is exact computation or a complete hand argument, agreeing across tools. **C** is a partial or single-route check. **D** is a hypothesis or report not yet checked.
  - An **independence level I0–I4** for how separate the checker was from the builder. **I0** means unchecked. **I1** means the same line of work, for example the same AI model. Higher levels mean more independent checks, up to fully outside replication.
  - A mark like **4K** means kernel-checked in Lean.

## Where the project stands (December 2026)

| Question | Status |
|---|---|
| Is JC(2) proved or disproved? | **No. JC(2) is open.** |
| Theorem R | **Open.** It is equivalent to JC(2). Local facts toward it are proved in the paper, Part III. |
| HardCore 1 | **Open.** |
| GGHV Prop. 4.3 case (2) at $(72,108)$, corner $(8,28)$: branches (a),(b) | **Eliminated in Lean:** no Keller pair has this shape. The proof uses only the three standard axioms. |
| GGHV Prop. 4.3 case (1) at the same corner: branch (c) | **Eliminated in Lean** on 2026-11-04, unconditionally within that normal form. |
| Is the degree pair $(72,108)$ therefore ruled out? | **Not unconditionally.** That needs two further facts: GGHV's Proposition 4.3 lists every possible shape (exhaustiveness), and every counterexample reduces to their normal forms. Both are still carried as assumptions, checked only in part (see `gghv-dependency-closure/`). |
| Claimed proof of JC(2) in arXiv:2612.15156v1 (Charbonnel) | **Refuted as written,** grade B/I1. Two of its propositions have counterexamples, worked out in the paper, Appendix C. This refutes that proof, not the conjecture. |

Recent corrections, made in the open:

- **Erratum W-P21 (PR #28, 2026-12-19).** The Lean theorem `prop21_two_a_of_b` turned out to be vacuous: its assumptions contradict each other. It no longer counts as evidence. The full record is in [`gghv-dependency-closure/errata/prop21-vacuity-2026-12-19/`](gghv-dependency-closure/errata/prop21-vacuity-2026-12-19/). Branches (a),(b),(c) and the papers do not depend on it.
- **Erratum W52-C1.** S5 (`kappa8_leak_value_354`) was withdrawn as vacuous and replaced by a repaired theorem with a witness. See the paper, §13.
- **Correction W64-C1.** The engine used at depths 8–9 left out a term, so results from those depths in waves 59–64 are withdrawn to statements about that engine. See the paper, §14.

Research after the December 18 edition, Theorem R waves 65–90, is pending a separate audit. It is not in this repository's claims.

## What is where

| Path | What it is |
|---|---|
| [`paper/`](paper/) | **Current paper**: LaTeX source, compiled PDF, figures, fonts, Appendix C check scripts, validator report |
| [`JC2D-branches_a_b_c_unified/`](JC2D-branches_a_b_c_unified/) | Lean proofs, certificates and scripts for branches (a),(b) and (c), plus replication material and reviews |
| [`branch_ab_v19/`](branch_ab_v19/) | Byte-identical copy of the branch-(a,b) v19 bundle. It stays at this path because build scripts and badges point here. |
| [`gghv-dependency-closure/`](gghv-dependency-closure/) | Work checking the GGHV results that the eliminations rely on, with errata |
| [`dicriticals-at-infinity/`](dicriticals-at-infinity/) | Lean and computer-algebra material for Theorem R (dicritical divisors at infinity) |
| [`tier1_blind_gghv43_nf2/`](tier1_blind_gghv43_nf2/) | An independent blind check of GGHV normal form (2) |
| [`topology-report/`](topology-report/) | Companion topology report (journal version of 2026-11-26) |
| [`TECHNICAL_GUIDE.md`](TECHNICAL_GUIDE.md) | Detailed technical guide: theorem names, verification commands, environment setup. This was the README until 2026-12-22. |
| [`REPRODUCTION_GUIDE.md`](REPRODUCTION_GUIDE.md), [`REPRODUCTION_ANSWER_KEY.md`](REPRODUCTION_ANSWER_KEY.md), `reproduction_key_checks.py` | How to rerun the project's own checks, and the expected values |
| `environment.yml`, `setup.sh`, `lean.toml` | Environment setup |
| [`archive/`](archive/) | Earlier paper editions, superseded drafts and stray files. Kept for the record; see [`archive/README.md`](archive/README.md) for what each was and what replaced it. |

Nothing has been deleted from this repository's history. Superseded material lives under `archive/`.
