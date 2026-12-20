# Leg 3 — [GGV1] Prop $2.1(2a)\to(2b)$ — report (COMPLETE)

**CLAIM:** [GGV1] Prop $2.1(2a)\to(2b)$ is proved in Lean 4 (kernel, permitted
triple, no sorry), modulo the carried (2a) hypothesis (Joseph [6]
Prop. 2.1(2), cited by [GGV1], not proved there).
**STATUS:** COMPLETE — both blockers KERNEL. `prop21_two_b_of_a` depends on
axioms [propext, Classical.choice, Quot.sound], no sorryAx. Whole-file
verification run `leg3_wform_r16`: FULL_EXIT=0, error count 0, Lean 4.34.0
on lean-build-3. Full axioms audit `leg3_wform_axioms_final`: FULL_EXIT=0,
error count 0, all 91 theorems depend only on subsets of the permitted
triple, no sorryAx.

## Claim registration (HLRE v5.1, Track F, before substantive analysis)

- **Target theorem:** `prop21_two_b_of_a` — the forward direction of [GGV1]
  Prop 2.1(2), i.e. `prop21_two` (as pinned in
  `d1_d2combine_2026-11-05.lean` ll.4337–4351) from its own hypotheses
  (homogeneity, bracket $\neq 0, (\tau,\mu) \neq (0,0), \gcd(m,n)=1, n\tau=m\mu)$ plus the
  (2a) hypothesis $\exists \alpha\neq0$, pEq (ppow termsP n) (pscale $\alpha ($ppow termsQ m)).
- **Source:** [GGV1] Prop 2.1, J. Algebra 471 (2017) 13–74. Published text on
  file at `.../phase4/retrieval/ggv1_published_full.txt` ll.316–~380; arXiv TeX
  `~/workspace/research/guccione-papers/tex/1401.1784/main.tex` ll.514–~600.
  Published and arXiv proofs of (2b) agree (modulo the published text's
  dropped $\neq$ glyph in "(2) Assume that [P,Q] = 0" — TeX has `[P,Q]\! =\! 0`,
  i.e. $\neq$; the (2a) citation and the (2b) argument are identical).
  > **SUPERSEDED 2026-12-19 (erratum W-P21): prop21_two pins [P,Q]≠0 but GGV1 Prop 2.1(2) assumes [P,Q]=0 (`\!` misread — in TeX `\!` is a negative thin space, not a negation; arXiv TeX, arXiv PDF and published text all read $[P,Q]=0$); prop21_two_a_of_b hypotheses jointly inconsistent (kernel-checked 4K/I1, same model); Prop 2.1(2) carried as an assumption, no valid proof either direction; does not touch branches (a)/(b)/(c), Prop 4.3, or the Dec 17/18 papers.** `prop21_two_b_of_a` (this leg) is VACUOUS in char 0 by the same inverted hypothesis (hand argument, B/I1, not kernel); its F1 grade is withdrawn as a content claim. Its proof content (`common_power_of_pow_eq`, `wform_of_homog`) is reusable once the pin is corrected. Erratum: Jacobian repo `gghv-dependency-closure/errata/prop21-vacuity-2026-12-19/ERRATUM_W-P21.md`.
- **Grade:** F1 (deductive, kernel) — the full forward direction went
  through kernel including the parametrization; no CONDITIONAL premise
  remains except the carried (2a) hypothesis itself.
- **Premise ledger (one row per blocker):**
  - (i) Univariate common-power lemma: $f^{n} = \alpha\cdotg^{m}$, gcd(m,$n)=1 \Rightarrow f$,g powers of
    a common polynomial. Status: PROVED KERNEL (`common_power_of_pow_eq`).
  - (ii) z-form reduction $P = x^{r/l}y^{s} f(z)$: Status: PROVED KERNEL in
    integer-exponent w-form $(w = x^{-\sigma}y^{\rho}, \rho$|k divisibility from
    $\gcd(\rho,\sigma)=1)$, inside the KTerm layer; rational exponents avoided
    (`wform_of_homog` + assembly `prop21_two_b_of_a`).
  - (2a) itself: CARRIED as an explicit hypothesis (Joseph [6] Prop. 2.1(2),
    cited by [GGV1]; not proved in [GGV1] and not proved here).
  - $\mu\tau<0$ case: NOT needed for the pinned statement — with m,$n : \mathbb{N}$,
    $n\tau=m\mu$, gcd=1, $\mu\tau<0$ is impossible; the w-form argument handles all $\mathbb{N}$
    cases uniformly (including the m=0 / n=0 degenerate cases, where the
    Bezout algebra still works).
  - l>1: NOT covered — the pinned `prop21_two` states R as a KTerm list
    (integer exponents, i.e. $L^{(1)})$, so the target is the l=1 case, i.e.
    the "if P,$Q \in L$ then $R \in L$" clause of the paper. The general l>1
    statement $(R \in L^{(l)}$ with fractional exponents) is NOT in the pinned
    statement and is out of scope for this leg.
- **Independence:** I0 (single Lean kernel proof; no second tool needed for a
  deductive claim).
- **What `common_power_coprime` does/does not do:** `common_power_coprime`
  $(d1_{d}2$combine l.6441) assumes an already-existing common $R_{0}$ with
  faceP = cP$\cdotR_{0}$^$m_{0}$, faceQ = cQ$\cdotR_{0}$^$n_{0}$ and re-coprimes the exponents by
  $R := R_{0}$^gcd. It does NOT prove the existence of a common power from
  $f^{n} = \alpha\cdotg^{m}$, and it does NOT touch the z-form reduction. It was not needed
  for the forward direction: the univariate lemma produces coprime exponents
  directly, and the Bezout step produces R directly.

## Grounding notes

- Reverse direction `(2b)→(2a)`: `prop21_two_a_of_b` (legF2a l.215) KERNEL
  modulo `prop21_two`'s own hypotheses — not re-proved here.
- Pinned `prop21_two` conclusion does NOT require R to be $(\rho,\sigma)$-homogeneous
  (only the pEq identities); the constructed R is in fact a monomial times a
  w-form, hence homogeneous, but that is not asserted by the pinned
  statement and was not separately stated.
- Published proof structure for (2b) from $(2a): \mu\tau<0 \to$ monomial case;
  $\mu\tau\geq0 \to z$-form, $f^{n}=\alphag^{m}$, univariate lemma (2.2), Bezout c,d with cm+dn=1,
  (a/l,b) := c(r/l,s)+d(u/l,v), $R := x^{a/l}y^{b} h(z)$.

## Per-blocker verdicts

- (i) Univariate common-power lemma: **KERNEL** — `common_power_of_pow_eq`
  in `leg3_univariate.lean` (also copied into `leg3_wform.lean` §B7),
  axioms [propext, Classical.choice, Quot.sound], no sorryAx. Verified on
  lean-build-3, Lean 4.34.0, run `leg3_univariate_r3`: FULL_EXIT=0, wall
  17 s, error count 0 (log `leg3_univariate_r3.log`). In the final whole-file
  audit (`leg3_wform_axioms_final.log`): `common_power_of_pow_eq` depends on
  axioms [propext, Classical.choice, Quot.sound]; auxiliary
  `factorization_finset_prod_pow` same list. Method: compare factorizations
  $(n \bullet$ fact $f = m \bullet$ fact g pointwise); coprimality gives m | fact f p,
  n | fact g p with equal quotients; h0 = product of normalized irreducible
  factors of f raised to (fact f p / m). Note: the proof supplies the
  `NormalizationMonoid` / `DecidableEq` instances on `K[X]` proof-internally
  (choice-based strong normalization + classical decidable equality); the
  statement of `common_power_of_pow_eq` carries no such hypothesis.
  Degenerate cases m=0 / n=0 handled separately (then n=1 / m=1 by
  coprimality).
- (ii) z-form reduction: **KERNEL** — `wform_of_homog` (§B6) +
  `prop21_two_b_of_a` (§B7) in `leg3_wform.lean`, axioms
  [propext, Classical.choice, Quot.sound] for both, no sorryAx (final audit
  `leg3_wform_axioms_final.log`). What was done, exactly: the z-form is
  carried in integer-exponent w-form — `w = x^{-σ}y^{ρ}`, every exponent on
  $a (\rho,\sigma)$-homogeneous line is `base + j • (-σ, ρ)` with $j : \mathbb{Z} ($from
  $\gcd(\rho,\sigma)=1$ via Bezout), and `wPoly ρ σ F` is the KTerm list of F's
  coefficients placed on that line. No extension of the KTerm layer was
  needed; no rational exponents appear anywhere. The assembly proves
  $F^{n} = C \alpha * G^{m}$ by coefficient comparison (the shift $\Delta$ between the two
  anchors is shown to be 0 by a two-sided nonvanishing argument using
  `coeffAt_wPoly_neg`), then applies (i) and Bezout (c,d with
  cm+dn=1, from `hcopN.isCoprime`) to build
  R = pmul [((c*r+d*u, c*s+d*v), 1)] (wPoly $\rho \sigma h0)$ with
  pEq termsP (pscale lamP (ppow R m)) and
  pEq termsQ (pscale lamQ (ppow R n)).

## Verification (truth-seeking-frontier computation gate)

- Lean 4.34.0 / Lake 5.0.0 on lean-build-3 (n2-standard-16, us-central1-a),
  project gen-lang-client-0391037020. All runs via `run_lean.sh` (VM lock
  acquired per run, released immediately after via trap).
- `leg3_wform_r16.log` — whole file (1,687 lines, 104 declarations):
  FULL_EXIT=0, error count 0, wall ~40 s. No `sorry` token in source;
  no sorryAx in log.
- `leg3_wform_axioms_final.log` — same file + 91 `#print axioms` lines:
  FULL_EXIT=0, error count 0, wall ~102 s. All 91 theorems depend only on
  subsets of [propext, Classical.choice, Quot.sound]; no sorryAx. Key lines
  (read verbatim from the log):
  - `'prop21_two_b_of_a' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'common_power_of_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'wform_of_homog' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'factorization_finset_prod_pow' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'coeffAt_pbracket_antisymm' depends on axioms: [propext, Quot.sound]`
  - `'exists_coeffAt_ne_zero_of_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]`
- Earlier stage runs: `leg3_wform_r5` (Stage B1, FULL_EXIT=0),
  `leg3_wform_r7` (Stage B2a, error count 0), `leg3_wform_r13` (Stage B2b,
  error count 0, wall ~47 s); intermediate runs r1/r3/r4/r6/r8–r12 recorded
  errors that were all fixed (see run log notes in the session record).
- Only linter warnings remain (deprecated `push_neg`/`if_pos`/`if_neg`,
  unused-variable and `letI` style notes); none affect the verdict.

## What it discharges

- Inventory R18: Prop $2.1(2a)\to(2b)$ moves from BLOCKED to KERNEL (modulo the
  carried (2a) hypothesis, which is an explicit hypothesis of the theorem,
  not a hidden premise).
- Together with the already-KERNEL reverse direction `prop21_two_a_of_b`,
  [GGV1] Prop 2.1(2) is now proved in both directions in Lean, conditional
  only on (2a) for the forward direction and on `prop21_two`'s own
  hypotheses in both directions.
- Downstream consumers (per inventory): Leg C `thm51_conditional` carries
  Prop 2.1(2b) — its Prop 2.1 dependency is now kernel-discharged up to the
  (2a) hypothesis; Leg B/E consumers of Prop 2.1 likewise. The (2a)
  hypothesis itself (Joseph [6] Prop. 2.1(2)) remains an external citation,
  not proved in [GGV1] and not proved here.

## What remains

- (2a) itself (Joseph [6] Prop. 2.1(2)) is carried as a hypothesis; proving
  it in Lean is a separate leg (outside this leg's scope).
- The l>1 statement $(R \in L^{(l)}$ with fractional exponents) is not in the
  pinned `prop21_two` and is not covered here; if a downstream consumer
  needs it, that is a separate leg (would require a fractional-exponent
  layer or a separate l>1 formulation).
- Filing: this leg's files live in scratch
  (`~/workspace/research/tooling/phase4_campaign/leg3_prop21/`); filing into
  repo 1 / the comb is the coordinator's call, not this leg's (no commit,
  file, or push was made here, per task).
- VM lean-build-3 was left RUNNING (leg 1b may still be using it); no VM
  was stopped or deleted.

## Files

- `leg3_report.md` — this file.
- `leg3_wform.lean` — the full development (1,687 lines): §§B1–B6
  (KTerm base, wPoly algebra, bracket lemmas, `wform_of_homog`) + §B7
  (`pEq_of_eq`, univariate copy, `prop21_two`, `prop21_two_b_of_a`).
- `leg3_univariate.lean` — blocker (i) standalone, KERNEL
  (`leg3_univariate_r3.log`, FULL_EXIT=0).
- `leg3_wform_r16.log` (+ `.ssh.log`) — whole-file verification, FULL_EXIT=0.
- `leg3_wform_axioms_final.lean` / `leg3_wform_axioms_final.log` (+ `.ssh.log`)
  — whole-file + 91 `#print axioms`, FULL_EXIT=0.
- `leg3_wform_r1.log` $\dots$ `leg3_wform_r15.log`, `leg3_wform_axioms.log` —
  intermediate runs (see session record for the error history).
- `run_lean.sh` — VM verification driver (lock acquire per run, trap release).
- `probe_names.lean`, `probe2.lean` $\dots$ `probe13.lean` (+ logs) — API probes.
