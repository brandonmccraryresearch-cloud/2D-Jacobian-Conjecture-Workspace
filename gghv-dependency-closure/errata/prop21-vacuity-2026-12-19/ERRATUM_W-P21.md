# Erratum W-P21: `prop21_two` / `prop21_two_a_of_b` are vacuous (2026-12-19)

Filed by Dragon on 2026-12-19 (America/Chicago), under Brandon's delegation. This erratum annotates the record. It deletes nothing: every original label is kept, struck through or annotated in place. All checks were done by the same model (I1).

## What was wrong

[GGV1] Prop 2.1(2) **assumes** $[P,Q]=0$. Our pinned definition `prop21_two` instead requires $[P,Q]\ne0$. The cause was a misreading of the TeX source `[P,Q]\! =\! 0` as "≠". In TeX, `\!` is a negative thin space, not a negation. Three source copies all read $[P,Q]=0$: the arXiv TeX `main.tex` l.514–540, the arXiv PDF text, and the published J. Algebra 471 (2017) text. That source check is B/I1.

Consequences:

1. **`prop21_two_a_of_b` is vacuous.** Its hypothesis list (`hP hQ hbr hne hcop hrat hb`) is jointly inconsistent over any characteristic-zero field. Hypothesis (2b) gives $P\simeq\lambda_PR^m$ and $Q\simeq\lambda_QR^n$. Then
   $$[P,Q]=\lambda_P\lambda_Q[R^m,R^n].$$
   Expanding by the Leibniz rule,
   $$[R^{a+1},R^b]=[R,R^b]R^a+R[R^a,R^b].$$
   Since $[R,R]=0$ and $[X,1]=0$, this gives $[R^m,R^n]=0$, which contradicts `hbr`. This is kernel-checked, **4K/I1**, as theorem `prop21_two_a_of_b_hyps_inconsistent`. Its "KERNEL-clean" label was therefore a type-check of an empty statement, not a content result.
2. **The pin itself is false.** It fails at $P=x^2$, $Q=y^3$, with weights $(1,1)$, $(\tau,\mu)=(2,3)$, $(m,n)=(2,3)$: the bracket coefficient at $xy^2$ is $6\ne0$, yet no common $R$ exists. Kernel-checked, 4K/I1, as `prop21_two_pinned_false_witness`.
3. **`prop21_two_b_of_a`** (leg 3, in tooling and not in this repo) has the same inverted hypothesis. In characteristic 0 it is vacuous too. Hand argument, **B/I1, not kernel**: if $P^n=\alpha Q^m$ with $m,n\ge1$, then
   $$0=[P^n,Q^m]=nm\,P^{n-1}Q^{m-1}[P,Q],$$
   so $[P,Q]=0$. If $n=0$, then $m=1$ and $Q$ is constant, so again $[P,Q]=0$. The case $m=0$ is symmetric.

## Ledger effect

[GGV1] Prop 2.1(2) has **no valid proof in either direction** in the record. It is **carried as an assumption**. It was already carried in the open link fields `link51_924` / `link51_927` of `MinimalPremises2`, so Theorem 2.1 stays CONDITIONAL exactly as before.

**Escalation: none.**
- Nothing in branches (a)/(b)/(c) uses these theorems.
- Nothing in GGHV Prop 4.3 (`prop43_conditional` rests on `Prop43Premises`) uses them.
- Nothing in Theorem 2.1's kernel content uses them.
- Nothing in the Dec 17/18 papers uses them.

All six files defining `prop21_two` are standalone `import Mathlib` scratch files and belong to no lake package. This text and import trace is B/I1. Theorem R, JC(2) and HardCore 1 remain OPEN, and the (72,108) status is unchanged.

## Annotated labels (originals kept)

| File | Label |
|---|---|
| `CORRESPONDENCE.md` l.171 | (2b)→(2a) KERNEL-clean → struck, VACUOUS |
| `gghv_full_assembly_inventory.md` l.625 (R18) | struck + annotation |
| `gghv_full_assembly_inventory.md` §6 (was l.844) | struck and **moved out of Discharged**; new carried item in the Honest headline: "Prop 2.1(2) — CARRIED as an assumption" |
| `lean/MANIFEST.md` l.793, l.798 | struck / "vacuous — see erratum" |
| `validation_g1/g1_validation_report_2026-11-07.md` l.39, l.115 | type-check PASS only; content vacuous |
| `G2-ENACTMENT-STEP-RECORD_2026-11-12.md` F13 | annotated: `prop21_two_b_of_a` VACUOUS in char 0 |
| `tooling/phase4_campaign/leg3_prop21/leg3_report.md` (outside this repo, unversioned) | annotated in place, with the pre-edit copy kept as `leg3_report.md.pre-erratum-W-P21` (pre-edit sha256 `c3a6e8c5ea92b8c653bd38cebba087961366e373bea565ded61ba1b2fdbc4017`); annotated copy here as `leg3_report_annotated_copy.md` |

The filed Lean files are **not edited**. `lean/SOURCE.sha256` here matches `lean/gghv_full_ggvstar_ggv1_2026-11-06.lean` on main (`1aab45bb…`).

## Files in this folder

- `lean/slice.lean` is a verbatim slice of `gghv_full_ggvstar_ggv1_2026-11-06.lean`. The ranges are in `SLICE_RANGES.txt`. The only change is that `import Mathlib` was replaced by targeted imports, because the full import exceeds the local 4 GiB memory cap.
- `lean/killtest_tail.lean` holds the kill test: `prop21_two_a_of_b_hyps_inconsistent`, `prop21_two_pinned_false_witness` and helper lemmas `kt_*`.
- `lean/corrected_tail.lean` holds the corrected pin and its witnesses:
  - `prop21_two_corr` takes nonzeroness plus **$[P,Q]=0$**;
  - `prop21_two_a_of_b_corr` is the (2b)→(2a) direction, for any field;
  - `prop21_two_a_of_b_corr_nonvacuous` is the AM-W54-CR3 witness $P=x^2$, $Q=x^3$, $R=x$;
  - `prop21_two_a_of_b_corr_witness_applied` applies the corrected theorem to that witness.
- `lean/all.lean` is `slice.lean` + `killtest_tail.lean` + `corrected_tail.lean`, and is the grade-bearing file. `lean/killtest.lean` is the slice plus the kill-test tail only.
- Grade-bearing run, 2026-12-19 ~19:25 CST, on local Lean 4.34.0:
  - `lean_check.py` verdict **PASS**, 0 errors;
  - `leanchecker --fresh` rc 0, 209.8 s, 1,569 MB;
  - all six theorems use the axioms `[propext, Classical.choice, Quot.sound]`.
  - Logs are `lean/full.json` and `lean/full.log`; quick runs are `run2.log` and `run3.log`; hashes are in `lean/FILES.sha256`.
- `REPORT_2026-12-19.md` is the full investigation report.

**Grades.**
- Kernel results: 4K/I1.
- Statement faithfulness to the filed theorem: B/I1 (same hypotheses, targeted imports).
- Faithfulness of the corrected pin to [GGV1]: B/I1, within the $l=1$, $m,n\in\mathbb N$ scope.
- The corrected pin is **scratch**. No filed Lean file was replaced.

**Not done.** `prop21_two_b_of_a_corr` was not compiled. It needs a targeted-import port of `leg3_wform_axioms_final.lean` with the two hypothesis lines changed.

## Licensed wording

- "The filed theorem `prop21_two_a_of_b` is vacuous: its hypotheses are jointly inconsistent over any characteristic-zero field (kernel-checked, 4K/I1, same model)."
- "The pinned `prop21_two` inverts the bracket hypothesis of [GGV1] Prop 2.1(2), which assumes $[P,Q]=0$ (B/I1, three source copies read); the pin is false at $P=x^2$, $Q=y^3$ (kernel, 4K/I1)."
- "Neither direction of [GGV1] Prop 2.1(2) has a valid discharge in the record; it is carried."
- "No elimination of branches (a), (b) or (c), no Prop 4.3 file and nothing in the Dec 17/18 papers depends on these theorems (text and import trace, B/I1)."
- "A corrected pin with a kernel-checked non-vacuousness witness exists in scratch (4K/I1), uncommitted as a replacement."

## Barred wording

- "Prop 2.1(2b)→(2a) KERNEL-clean" or "(2a)→(2b) KERNEL modulo (2a)", used as content claims.
- Any claim that this finding weakens or strengthens the status of (72,108), Theorem R or JC(2).
- "Academia/Dragon proved Prop 2.1."
- "Vacuous in every characteristic", used as a *kernel* claim. The mathematics holds in every characteristic, but the kernel proof is characteristic 0 only.

Provenance: the defect was first flagged as CP-4 in the Academia Co-scientist batch-1 audit, which is outside work. It was confirmed here by kernel kill test.
