# Topology report, journal edition (2026-11-26)

`main_journal.tex` / `main_journal.pdf`: journal-styled edition of the corrected report (23 pp.). Text identical to `main_corrected.tex` (Brandon's upload `Corrected__2__0_gmtg.tex`); styling and link changes are listed in `STYLE_CHANGES.md`.

Build (TeX Live 2026, LuaLaTeX; Noto Sans and Fira fonts from TeX Live; Noto Sans Math v3.000 is in `fonts/`):

    lualatex main_journal.tex && lualatex main_journal.tex && lualatex main_journal.tex

`main_corrected.*` is the 2026-11-25 corrected edition, kept for comparison (it reads the math font from an absolute path; `main_journal.tex` uses `./fonts/`). `audit/` holds the claim-by-claim audit and its scripts, `original/` the report as received.
