# Archive: superseded and stray files

These files were moved here on 2026-12-22, when the repository was reorganised so that the current paper sits at the top level in [`../paper/`](../paper/). Everything was moved with `git mv`. Nothing was deleted, and each file's full history is still in git; use `git log --follow <path>` to follow it.

**Do not cite anything here as current.** For the current paper and project status, start at the [repository README](../README.md).

## Earlier editions of the combined paper

| Item (path under `archive/`) | What it was | Replaced by |
|---|---|---|
| `papers/root/combined_paper_final_2026-11-04.tex`, `.pdf` | Combined branches-(a,b,c) elimination paper of 2026-11-04. Until 2026-12-22 it sat at the repository root as the "canonical" paper. | The edition of 2026-12-18 in `paper/` |
| `papers/dicriticals-at-infinity-paper/combined_paper_final_2026-11-04.tex`, `.pdf` | Copy of the 2026-11-04 paper inside the dicriticals folder, including the 2026-11-12 G2 step-record text, so it differs slightly from the root copy | Edition of 2026-12-18 |
| `papers/dicriticals-at-infinity-paper/validation_report_2026-11-04.md` | Validation report for the 2026-11-04 edition | `paper/VALIDATOR_REPORT_2026-12-22.md` (current edition) |
| `papers/dicriticals-at-infinity-paper/combined_paper_final_2026-11-22.tex`, `.pdf`, `CHANGES_2026-11-22.md` | Edition of 2026-11-22: rendering and title fixes only, no mathematical change | Edition of 2026-12-18 |
| `papers/dicriticals-at-infinity-paper/v2026-11-25/` | Edition of 2026-11-25, 99 pp., with its figures, fonts, changelog and validation notes | Edition of 2026-12-18 |
| `papers/dicriticals-at-infinity-paper/v2026-12-17/` | Edition of 2026-12-17: waves 54–64, engine correction W64-C1. Its own validation is included. | Edition of 2026-12-18, which is this text plus the remark and Appendix C on the claimed proof in arXiv:2612.15156v1 |

## Withdrawn drafts

| Item | What it was | Replaced by |
|---|---|---|
| `papers/dicriticals-at-infinity-paper/two_dicritical_closure.tex`, `.pdf` | Draft of 2026-10-01 claiming that no Keller map has two dicritical divisors at infinity. The claim is **false as worded** and was withdrawn on 2026-11-04; see `SUPERSEDED_2026-11-04.md` beside it. | Part III of the current paper: the corrected Theorem R ("at most one"), which is open and equivalent to JC(2) |
| `papers/dicriticals-at-infinity-paper/two_dicritical_closure_rewrite.tex`, `.pdf` | Later rewrite of the same draft. Also superseded. | Part III of the current paper |
| `papers/dicriticals-at-infinity-paper/SUPERSEDED_2026-11-04.md` | The withdrawal notice for the two-dicritical draft, with file hashes and reasons | Kept here beside the drafts it describes |

## Stray files

| Item | What it was | Replaced by |
|---|---|---|
| `misc/TEST_ACCESS_20261110.md` | One-line write-access test by the research assistant, 2026-11-10. The file itself says it can be removed. | Nothing; it carries no content |

## Left in place on purpose

These may look redundant but were **not** moved, because scripts, checksums or links point to their paths:

- `branch_ab_v19/`: a byte-identical copy of `JC2D-branches_a_b_c_unified/branches_a_b/`. The verification commands, the Lean badge and the checksum manifests use this path.
- `dicriticals-at-infinity/CHECKSUMS.*` and `BUILD_STATUS.md`: these list the old `dicriticals-at-infinity/paper/...` paths as historical records. The files now live at `archive/papers/dicriticals-at-infinity-paper/...` (older editions) and `paper/` (the 2026-12-18 edition).
