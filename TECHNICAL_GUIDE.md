# 2D Jacobian Conjecture Workspace

> **Note (2026-12-22):** This is the detailed technical guide that was the repository README until 2026-12-22. The plain-language overview is now [README.md](README.md). This guide predates the reorganisation. The current paper is in [`paper/`](paper/), not `combined_paper_final_2026-11-04.*`, which is now under [`archive/papers/root/`](archive/papers/root/). The two-dicritical material is under `JC2D-branches_a_b_c_unified/reviews/two_dicritical/`, not `branch_two_dicritical/`. Lean, certificate and script paths are unchanged.


[![Lean](https://img.shields.io/badge/Lean-4.34.0-blue)](branch_ab_v19/lean/lean-toolchain)
[![Status](https://img.shields.io/badge/status-research_workspace-orange)](#research-status)

A public research workspace for computational and machine-checked work on the two-dimensional Jacobian conjecture. The repository contains Lean 4 formalizations, exact Python and Singular computations, LaTeX papers, verification bundles, independent reproduction guides, and material related to GGHV Proposition 4.3.

**Author:** Brandon D. McCrary (ORCID: [0009-0008-2804-7165](https://orcid.org/0009-0008-2804-7165))

> [!IMPORTANT]
> This repository does **not** claim a completed proof of the plane Jacobian conjecture. The eliminations in it are narrow, conditional, or both:
>
> - Branches (a), (b), and (c) concern specific normal forms of a surviving GGHV degree pair.
> - The GGHV proposition, its exhaustiveness, and the reduction from an arbitrary Keller pair to the proposition's normal forms are not all proved unconditionally here.
> - Some auxiliary claims and drafts remain incomplete or were withdrawn after review.
> - A kernel check proves only the formalized statements and the assumptions supplied to them. It does not certify that an imported external theorem has the correct mathematical interpretation.

## Current research status

| Work area | Location | Status | Scope |
|---|---|---|---|
| Branches (a,b) | `branch_ab_v19/`, `JC2D-branches_a_b_c_unified/branches_a_b/` | Lean proof of narrow normal-form elimination | GGHV normal form (2), degree-(8,28) case |
| Branch (c) | `JC2D-branches_a_b_c_unified/branch_c/` | Lean elimination completed 2026-11-04 | GGHV normal form (1), degree-(72,108) case |
| GGHV dependency closure | `gghv-dependency-closure/` | In progress; much of the Phase 1 work proved or recomputed, with named carried premises | Imports and exact statements needed to use GGHV machinery |
| Independent GGHV normal-form (2) verification | `tier1_blind_gghv43_nf2/` | Blind verification verdict: `DO NOT EXIST` | Independent check recorded in `LOG.md` |
| Two-dicritical-divisor claim | `branch_two_dicritical/` | **False or incomplete as currently written** | Superseded drafts retained for provenance |
| Dicritical-at-infinity programme | `dicriticals-at-infinity/` | Active/experimental | Not an established resolution of the conjecture |

## Scope of the repository

GGHV Proposition 4.3 is a classification result for surviving configurations of a hypothetical plane counterexample pair. This repository organizes parts of that classification into branches:

| Branch | GGHV normal form | Degree split | Main status |
|---|---|---|---|
| (a), (b) | form (2) | degree-(8,28) | No solution proved for the normalized formal branch |
| (c) | form (1) | degree-(72,108) | Chart obstruction discharged and the branch-elimination theorem proved in Lean |

All concrete formal work uses the Jacobian condition

$$[P,Q] = \lambda x^2, \qquad \lambda \neq 0,$$

and much of the exact arithmetic is performed over

$$K_5 = \mathbb{Q}[w]/(R), \qquad R(w)=w^5-w^4+3w^3+3w^2+26.$$

The polynomial $R$ is irreducible over $\mathbb{Q}$ in the formalized and exact computations relevant to this workspace.

### What the repository does establish

- Branches (a) and (b) are eliminated in the Lean formalization for GGHV normal form (2).
- Branch (c) is eliminated in Lean for GGHV normal form (1), using a branch-C certificate with a modular inverse and six formal data hypotheses.
- Selected exact eliminants, ranks, chart counts, certificate identities, and block inverses are checked by scripts or independently reproduced by tools in the repository.
- Several GGHV subsidiary statements are proved conditionally in Lean or recomputed independently by computer algebra, with their premises explicitly listed.

### What it does not establish

- It does not prove GGHV Proposition 4.3 in an unconditional, self-contained sense unless all carried external premises are independently accepted.
- It does not prove that the GGHV classification is exhaustive for every Keller pair.
- It does not re-derive the reduction from the plane Jacobian conjecture to GGHV Proposition 4.3.
- It does not prove the full plane Jacobian conjecture.
- It does not claim that every degree pair in the GGHV list has been resolved by the repository.

## Repository layout

| Path | Contents |
|---|---|
| `JC2D-branches_a_b_c_unified/` | Unified workspace for branches (a), (b), and (c) |
| `JC2D-branches_a_b_c_unified/branches_a_b/` | Branch-(a,b) elimination package, including Lean sources, certificates, scripts, and paper |
| `JC2D-branches_a_b_c_unified/branch_c/` | Branch-(c) elimination package and grade-A/K₅ certificates |
| `JC2D-branches_a_b_c_unified/replication/` | Independent blind-replication materials for branch-(c) and associated work |
| `JC2D-branches_a_b_c_unified/TECHNICAL_MAP.md` | Technical cross-reference for mathematics, implementations, trust assumptions, and verification paths |
| `branch_ab_v19/` | Root-path copy of the v19 branch-(a,b) bundle, maintained byte-identically with `branches_a_b/` |
| `gghv-dependency-closure/` | Phase-based dependency closure of GGHV and cited GGV machinery |
| `dicriticals-at-infinity/` | Formal and computational material concerning dicritical divisors at infinity |
| `branch_two_dicritical/` | Retained draft and Lean material for the now-rejected two-dicritical claim |
| `tier1_blind_gghv43_nf2/` | Independent blind verification of GGHV Proposition 4.3 normal form (2) |
| `topology-report/` | Topological and cross-domain reports associated with the research programme |
| `combined_paper_final_2026-11-04.pdf` | Canonical combined branches-(a,b,c) elimination paper |
| `combined_paper_final_2026-11-04.tex` | LaTeX source of the combined elimination paper |
| `REPRODUCTION_GUIDE.md` | I1-style protocol for rerunning this project's own scripts |
| `REPRODUCTION_ANSWER_KEY.md` | Recorded expected values for the reproduction protocol |
| `reproduction_key_checks.py` | Machine-readable comparator for reproduction values |
| `environment.yml` | Conda environment for Python, scientific packages, Singular, and elan |
| `lean.toml` | Root Lean configuration placeholder/toolchain note |
| `setup.sh` | Environment setup entry point |

## Branches (a) and (b)

The branch-(a,b) package eliminates GGHV normal form (2) in the degree-(8,28) split.

### Main formal results

The principal Lean theorem is `main_theorem`, which states the branch-(a,b) normal form has no Keller solution. The package also formalizes:

- `chartClassification_holds`, which classifies normalized chart solutions;
- the five $K_5$-conjugate $m=7$ chart points;
- the lower-edge rigidity result `lower_edge_rigidity`;
- `a816_eq_zero`, a Corollary 1.2 result for $a_{8,16}=0$;
- separate kernel-checked $m=3$ and $m=5$ chart classifications;
- `main_theorem_lower_edge`, which rules out normal form (2) through the vertex $(8,16)$.

### Lean axiom level

The principal branch-(a,b) theorem and related certificate theorems use only the permitted standard axioms

```text
propext
Classical.choice
Quot.sound
```

or subsets thereof, for audited statements. These axioms describe kernel-level logical choices and quotient soundness; they are not external computational assumptions unless an external statement is imported by the theorem.

### Package contents

- `lean/`: Lean 4 sources and verification scripts.
- `lean/Jacobian/ChartProof/`: generated proof modules and 111/111 identity checks.
- `lean/certgen/`: exact Python/SymPy/python-flint generators and independent checkers.
- `lean/Jacobian/B26*`: $m=3$ and $m=5$ chart formalizations.
- `lean/Jacobian/A816/`: lower-edge rigidity formalization.
- `paper/`: 34-page XeLaTeX source and shipped PDF.
- `scripts/`: Gröbner, certificate, rank, and regeneration utilities.
- `logs/`: build, axiom, control, and certificate logs.
- `audits/`: external audit material and errata.
- `CHECKSUMS.md5` and `CHECKSUMS.sha256`: shipped-bundle manifests.
- `verify_v19.sh`: one-command checksums, scripts, identity, certificate, and paper checks.

### Verification commands

```bash
cd branch_ab_v19/lean
lake exe cache get
LEAN_NUM_THREADS=1 bash verify_branch_ab_lean.sh
CONTROLS_JOBS=1 bash controls.sh
CONTROLS_JOBS=1 bash controls_a816.sh
bash certgen/check_regeneration.sh
```

Quick exact checks that do not require a Lean build:

```bash
cd branch_ab_v19
python3 lean/certgen/chartproof/independent_check.py
python3 lean/certgen/chartproof/saturation_check.py
```

The second check requires Singular.

### Evidence and provenance

The branch-(a,b) package includes a 35-minor obstruction certificate, exact eliminants, an $a_{8,16}$ lift certificate, and checks for byte-identity of generated data. It also contains a recorded build/status ledger and checksum manifests. These artifacts are strongest as a narrow exact-certificate package; they do not independently re-prove GGHV's external assumptions.

## Branch (c)

Branch (c) concerns GGHV normal form (1), the degree-(72,108) case and stratum

$$b_{11,20}=0.$$

### Formal result

The Lean development establishes

$$\texttt{ChartEmptyC\_T1ne0}
  \rightarrow \texttt{ChartEmptyC}
  \rightarrow \texttt{DescentClaimC}
  \rightarrow \neg\exists P\,Q\,\lambda,$$

with $\lambda\neq0$, $P,Q$ in the branch-(c) normal form, and

$$[P,Q]=\lambda x^2.$$

The concrete Lean theorem `challenge_target` was proved 2026-11-04. `branch_c_eliminated` was then proved with no hypotheses and the permitted standard-axiom triple.

The proof chain uses:

1. A Macaulay/pivot-block certificate;
2. The explicit modular inverse $C$ at $p=32003$;
3. A Lean certificate $A1$ with $C \cdot M_S=I$;
4. An $A2$ assembly relating $M_S$ to the six evaluated chart generators;
5. `hsupp2` for support/symbolic compatibility;
6. The bridge $\texttt{Fpoly}=\texttt{Fpoly2}$;
7. Instantiation of `chartEmptyC_T1ne0_of_certificate` at concrete data;
8. The chart and T1-zero composition, yielding branch-(c) elimination.

### Concrete certificate data

The branch-(c) concrete instantiation is:

```text
rho = Fin 3199
p   = 32003
w0  = 11147
```

The certificate package also supplies:

- `hw0`;
- `hscale`;
- `prime32003`;
- `hmon`;
- `hr1`;
- `hsupp2`.

The Lean proof no longer relies on the earlier rank argument as the only evidence. The rank argument remains important corroboration and is independently reproducible.

### Earlier and later status

Before 2026-11-04, branch (c) was supported by a Grade-B argument based on an exact Macaulay rank lemma and rank computations at finite fields. It is still documented as a reproducibility and corroboration result. The 2026-11-04 filing supersedes it as the underlying chart-emptiness premise: the premise is now discharged in Lean rather than merely imported from external rank computations.

### Verifying branch (c)

```bash
cd JC2D-branches_a_b_c_unified/branch_c
bash verify_branch_c.sh

cd rank_lemma_check
bash run.sh
```

The rank-lemma suite builds a sparse matrix $M_{24}$ and checks its pivot block, generated Lean files, negative controls, and exact matching to Lean conditions.

Memory and time depend strongly on Lean and Singular versions. The rank suite uses approximately a gigabyte or more of memory for some Lean processes and is normally recorded as a separate, machine-dependent log.

## Independent reproduction

There are two substantially different kinds of reproduction in this repository:

### I1: rerun the project's code

The reproduction guide

- `REPRODUCTION_GUIDE.md`

explains how to rerun checksums and scripts on another machine. This protocol is useful for testing machine independence and file preservation, but it does not create an independent proof: the scripts and the answer key are from the same project.

Run:

```bash
# Branch (a,b)
cd branch_ab_v19
md5sum -c CHECKSUMS.md5
sha256sum -c CHECKSUMS.sha256
bash verify_v19.sh

# Branch (c)
cd JC2D-branches_a_b_c_unified/branch_c
md5sum -c CHECKSUMS.md5
sha256sum -c CHECKSUMS.sha256
bash rank_lemma_check/run.sh
bash verify_branch_c.sh
```

Do not open `REPRODUCTION_ANSWER_KEY.md` until the target branch has been run and all outputs have been recorded.

### I3: independent implementation

A stronger blind replication means implementing the computations from mathematical definitions in fresh code without using the project's scripts or answer values.

The current independent guide is:

```text
JC2D-branches_a_b_c_unified/replication/INDEPENDENT_REPLICATION_GUIDE.md
```

It separates the blind question from the answer key. A replicator should not use the old rank-lemma `I3_REPLICATION_SPEC.md` for a blind exercise because that specification explicitly states expected values.

A blind replication should record:

- exact environment;
- source revision;
- independent matrix construction;
- rank calculations;
- any negative controls;
- raw output and exit codes;
- a branch-by-branch match/mismatch report.

## GGHV dependency closure

The `gghv-dependency-closure/` package contains work aimed at closing or exposing the assumptions beneath GGHV Proposition 4.3 and its cited machinery.

### Coverage

The package includes Lean modules and Singular recomputations for:

- GGV1 Proposition 8.2(2);
- GGV1 Corollary 7.4;
- GGV1 Theorem 2.1;
- GGV* Theorem 7.3;
- GGV* Proposition 3.29;
- GGV* Proposition 1.13;
- GGV* Proposition 2.1;
- the D2 combine and power-law lemmas;
- relevant face and coefficient identities;
- the degree-(72,108) candidate list;
- the final GGHV assembly under explicitly named premises.

The package also contains status maps, 78 verification logs, 37 Lean source files, and separate Phase 2 synthesis and bibliography materials.

### Evidence grades

The repository uses several distinct kinds of evidence:

| Grade/label | Meaning |
|---|---|
| `KERNEL` | The Lean kernel proves the narrow formalized statement |
| `CONDITIONAL` | The result is proved only from explicitly named unproved premises |
| `I1` | A project script or exact recomputation is rerun on another implementation or machine |
| `I3` | An independent blind implementation is used |
| `BLOCKED` | External text or completeness evidence is missing |
| `OPEN` | The question has not been settled by the package |

### Named open or carried premises

Important carried conditions include:

- Joseph Lemma 2.2;
- the homogeneity form of that lemma;
- Lema Joseph;
- completeness of the [GGV5] enumeration;
- the published [GGV1] §7 text;
- `alineados(2a)` and the associated common-power form;
- the $m,n>1$ deviation or repair;
- [GGV5] enumeration completeness;
- the exact relationship between hand-derived polynomial systems and the geometric problem.

These dependencies must be read literally. A kernel proof is not an audit of the premise, and a Singular recomputation is not a proof of enumeration completeness.

## The two-dicritical-divisor claim

The claim that no Keller map admits two dicritical divisors is not accepted in the repository as currently stated.

### Findings

- As written for all Keller maps of degree at least 2, the statement is false: a pencil may have a base point at infinity and an affine base point after translation.
- The intended statement—at most one dicritical at infinity—is equivalent to a strong form of the plane Jacobian problem.
- The proposed `thm:e1` obstruction theorem is false as stated because an $x$-degree assumption was misread as total degree.
- The $m=1$ bridge was only computed for a low degree, not every degree.
- The constant-leading-form argument for $m\geq2$ remains a proof sketch.
- Some bridge premises concerning two dicritical points over the second exceptional curve are asserted rather than derived.
- Satellite centers and other geometric cases are not fully covered.

The `branch_two_dicritical/` and `dicriticals-at-infinity/` directories therefore retain drafts, counterexamples, Lean experiments, and rewrites for audit and revision. They should not be cited as a settled theorem.

## Grade-A branch-(c) package

The branch-(c) grade-A package contains eight core Lean modules:

```text
R67Data
R109Data
IrreducibleR
IrreducibleR109
K5Field
Transfer
Macaulay
Axioms
```

The package was reported green in 2026-11-05 under Lean 4.34.0 and Mathlib 4.34.0. The 22 audited theorems use the permitted standard axioms or subsets thereof, and no `sorryAx` was reported.

Green build status means:

- the grade-A modules compile;
- audited theorem dependencies are as stated;
- the certificate and field machinery was repaired and rebuilt.

Green build status does **not** mean that GGHV exhaustiveness or the conjecture was proved unconditionally.

## Environment setup

The recommended Python environment is specified in `environment.yml`:

- Python 3.11;
- NumPy;
- SciPy;
- Matplotlib;
- Jupyter/JupyterLab;
- SymPy;
- Singular;
- elan for Lean tooling;
- Git and Make.

The environment file does not pin all exact package versions. Reproduction users should record package versions for reproducibility reports.

### Create the environment

```bash
conda env create -f environment.yml
conda activate jacobian-conjecture-2d
```

Or run:

```bash
bash setup.sh
```

That setup script creates or updates the Conda environment and invokes Lean tooling. For branch-specific builds, prefer the setup script in `branch_ab_v19/lean/setup.sh`, which pins the branch's Lean toolchain and fetches Mathlib.

### Required tools

| Tool | Typical role |
|---|---|
| Python 3.11+ | Script and exact-computation entry points |
| python-flint 0.9.0 | Exact $K_5$ arithmetic used by certificate scripts |
| NumPy/SymPy | Matrix and symbolic work |
| Singular 4.4.1 | Gröbner-base and elimination checks |
| PARI/GP | Selected span and arithmetic checks |
| Lean 4.34.0 | Branch and dependency formalization |
| Mathlib v4.34.0 | Lean library dependency |
| XeLaTeX 2026 | Paper recompilation |
| Fira Sans/Mono/Math | The paper font set |

`python-flint` must be installed separately because the Conda file covers the main scientific environment but not the pinned `python-flint==0.9.0` package.

## Building Lean

The branch-(a,b) Lean project is pinned with `lean-toolchain` and `lake-manifest.json` under `branch_ab_v19/lean/`.

```bash
cd branch_ab_v19/lean
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
bash verify_branch_ab_lean.sh
```

For branch (c), use:

```bash
cd JC2D-branches_a_b_c_unified/branch_c
bash verify_branch_c.sh
```

Lean builds are resource-intensive. The repository notes recommend limiting parallelism with `LEAN_NUM_THREADS=1` or `JOBS=1` on machines with limited memory.

## Paper files

All main papers use Fira Sans for text, Fira Mono for code, and Fira Math for mathematics.

| Paper | Location | Pages |
|---|---|---:|
| Branch (a,b) elimination v19 | `branch_ab_v19/paper/branch_ab_elimination_v3.pdf` | 34 |
| Branch (c) elimination | `JC2D-branches_a_b_c_unified/branch_c/paper/branch_c_elimination.pdf` | 18 |
| Two-dicritical draft, superseded | `branch_two_dicritical/paper/two_dicritical_closure.pdf` | 6 |
| Dicritical rewrite | `branch_two_dicritical/paper/two_dicritical_closure_rewrite.pdf` | 19 |
| Combined branch-(a,b,c) paper | `combined_paper_final_2026-11-04.pdf` | 67 |

Page counts should be verified with `pdfinfo` when rebuilding or redistributing PDFs.

The combined paper is the current canonical combined document for branches (a), (b), and (c), subject to the scope limitations in this README. The two-dicritical papers are retained drafts and must not be interpreted as settled work.

## Reproduction report format

For an external reproduction, produce `REPLICATION_REPORT.md` containing:

```markdown
# Reproduction Report

- Replicator:
- Date range:
- Branches reproduced:
- Verdict: PASS / PASS WITH NOTES / FAIL

## 1. Environment

## 2. Branch (a,b)

### 2.1 Checksums
### 2.2 Master verification
### 2.3 Exact scripts
### 2.4 Paper build
### 2.5 Lean build

## 3. Branch (c)

### 3.1 Checksums
### 3.2 Rank-lemma suite
### 3.3 Lean verification

## 4. Discrepancies

## 5. Notes
```

A mismatch can be a real result only after a clean rerun and comparison with the exact record. Known acceptable variations include wall-clock time, temporary paths, parallel log ordering, and the 34-or-35 page line-breaking variation for the branch-(a,b) paper. Numeric mismatches, checksum failures, rank differences, changed counts, and unexpected exit codes require investigation.

## Research limitations and status language

The repository is deliberately granular about status. When reading an artifact, distinguish among:

- **A Lean theorem**: kernel-verified for the formalized statement;
- **A conditional Lean theorem**: kernel-verified but depending on named unproved assumptions;
- **A certificate**: a machine-checkable witness for one exact claim;
- **An exact recomputation**: independent support for a computation, not a proof of the underlying proposition;
- **A blind replication**: stronger evidence of numerical or implementation independence;
- **A published or cited external proposition**: an imported assumption unless formally reconstructed here;
- **A geometric claim**: not established merely because an algebraic bridge is formalized.

The repository may use terms such as `eliminated`, `proved`, or `kernel-checked` for a narrow normal form or formal theorem. They are not intended to imply a complete solution of the Jacobian conjecture unless the broader reduction is explicitly included.

## Contributing or adding results

For changes to a formal package:

1. Preserve existing files and their documented hashes unless a revision is intentional.
2. Update the corresponding build/status file.
3. Regenerate and check manifests after bundle changes.
4. Run the relevant package verification script.
5. Record `sorry`, `axiom`, and `native_decide` usage explicitly.
6. Separate same-code reproduction from independent implementation.
7. State every external premise and every scope boundary.
8. Do not overwrite historical logs when a revision changes expected values; preserve dated runs.

For a new proof claim, include:

- the exact Lean statement;
- the import graph;
- the axiom report;
- source-location traceability;
- exact or symbolic certificates;
- a reproduction procedure;
- a negative-control or false-positive test;
- a clear statement of what the theorem does not prove.

## License and archival use

No repository license is declared. External reuse or redistribution should therefore be discussed with the repository author, especially for copied source, certificates, generated data, and papers.

The repository bundles historical drafts and superseded status reports. Before citing a result, consult the latest status file in the relevant package and verify that the claim is not contradicted by a later review or correction.

## Suggested reading order

1. This README.
2. `JC2D-branches_a_b_c_unified/TECHNICAL_MAP.md`.
3. `JC2D-branches_a_b_c_unified/branches_a_b/README.md`.
4. `JC2D-branches_a_b_c_unified/branch_c/README.md` and `branch_c/GUIDE.md`.
5. `REPRODUCTION_GUIDE.md`, followed by the separate answer key.
6. `gghv-dependency-closure/MANIFEST.md` or `gghv-dependency-closure/CORRESPONDENCE.md`.
7. Any package-specific `BUILD_STATUS.md` or `GRADE_A_STATUS*.md` file.

For the blind-verification route, use `JC2D-branches_a_b_c_unified/replication/INDEPENDENT_REPLICATION_GUIDE.md` and keep expected-value documents sealed until computation is complete.
