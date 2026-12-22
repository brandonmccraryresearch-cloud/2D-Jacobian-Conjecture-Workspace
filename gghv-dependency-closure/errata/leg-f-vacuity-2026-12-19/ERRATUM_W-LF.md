# ERRATUM W-LF — Leg F / §6-F conditional premises are unsatisfiable (2026-12-19)

**Status:** DRAFT prepared by a same-model subagent (I1). Not yet applied to the Jacobian repo (see "Application" below).

## What was wrong

Two filed Lean results were recorded as CONDITIONAL discharges. Their hypotheses cannot all hold, so each theorem is vacuously true: it proves nothing about the intended mathematical objects.

1. `prop329_of_data` (`gghv-dependency-closure/lean/gghv_full_ggvstar_2026-11-06.lean`, l.5593, sha256 `6ec4bcea…0f43`), [GGV2] Prop 3.29.
   - Its hypothesis `hfin` asks for a `FinitasData` for **every** `AdmStep`.
   - `FinitasData` requires `hℓ : -(ρ+σ) < u` together with `hvCprev : dirVal ρ σ Cprev = u`.
   - Concrete counter-instance: $R = x + x^3y$, $G = -\tfrac12x^{-1} - \tfrac12xy$, direction $(\rho,\sigma)=(1,-2)$, $C_{prev}=(3,1)$, $C_{new}=(1,0)$. Here $[G,R]=R$ (with $\ell_{\rho,\sigma}$ bracket), so it is a valid `AdmStep`. But $u = \rho\cdot3+\sigma\cdot1 = 1$, while $-(\rho+\sigma) = 1$, so `hℓ` would need $1<1$.
   - Lean: `prop329_of_data_hfin_false` proves `¬ hfin`; `prop329_of_data_hyps_inconsistent` derives `False` from the full filed hypothesis list over ℚ.
   - Inherited by its users: `prop329_84_of_data`, `remark331_of_data`, `llc_84_excluded_of_data`.
2. `f_discharge_lp_s6` (`gghv-dependency-closure/lean/gghv_full_laurent_2026-11-06.lean`, l.1681, sha256 `90e9486b…a816`), §6 F-construction.
   - Its hypothesis `h` quantifies over **every** series `C` and every unit `u` with `↑u = C`, requiring the `GGV1InputsLp` cancel/leading facts for `FpolyLp`.
   - Instantiated at `C = 1` the coefficient at $-3$ is $0$; instantiated at `C = x` (unit `single (-1) 1`) it is $1$. The two requirements contradict each other.
   - Lean: `f_discharge_lp_s6_h_inconsistent` (`h` gives `False` for every Q, α) and `f_discharge_lp_s6_hyps_inconsistent` (the full verbatim hypothesis list gives `False`).

## Kernel evidence

- Build: the **entire** pinned file, verbatim, with only the `import Mathlib` line replaced by targeted Mathlib imports (memory cap on this machine), followed by the kill-test tail. Lean v4.34.0, flock `heavy.lock`, RSS watchdog, `leanchecker --fresh` (full mode).
- Results: see `RUNS.md` in this folder (filled from `s1_full.json` / `s2_full.json`).
- Axioms of every kill-test theorem: `[propext, Classical.choice, Quot.sound]`.
- Grade: kernel content 4K/I1 (same model). Faithfulness of the statements to the filed source: B/I1 (whole-file verbatim build; the only change is the import line).

## What changes

- Ledger credits for E3 (Leg F part) and E19 (F part) revert from CONDITIONAL to **CARRIED** (premise unmet: no satisfiable premise bundle has been stated).
- [GGV2] Prop 3.29, Remark 3.31 forcing, and the §6 F-step stay carried as assumptions of the paper; no valid formal derivation in either direction exists in the record.

## What does NOT change

- Branches (a)/(b)/(c) of GGHV Prop 4.3 case (8,28), their Lean eliminations, Prop 4.3 itself, the kernel content of `theorem21_minimal_v2`, and the Dec 17/18 papers.
- Theorem R, JC(2), HardCore 1 remain OPEN. (72,108) is not excluded unconditionally; GGHV exhaustiveness and the reduction chain remain ledgered.

## Wording fixes in the same erratum

- G2 record: "kernel-verified attempts 121/124" → "attempts 121/124 recorded a consistent candidate (modular, not kernel)".
- Leg D `ValAxioms`: "uninstantiable" → "cannot encode the intended nontrivial valuations" (it is instantiated by $w\equiv0$; see `ValAxiomsOrig.forces_zero`).

## Licensed / barred wording

- Licensed: "`prop329_of_data` and `f_discharge_lp_s6` are vacuous: their hypotheses are jointly unsatisfiable (kernel-checked, 4K/I1, same model); the E3 Leg-F and E19 F credits revert to CARRIED."
- Barred: "Prop 3.29 / F-step CONDITIONAL-discharged" as a content claim; any statement that this erratum changes the status of (72,108), Theorem R, or JC(2); "ValAxioms uninstantiable" without the qualifier.
