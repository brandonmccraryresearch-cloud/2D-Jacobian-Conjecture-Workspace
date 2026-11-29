# W35-P43c PREREG addendum 2 (sealed on the VM BEFORE plant PG v2 runs and before the consumer query runs)

Disclosed: run r7 built Poly, Items, Red, Ax EXIT 0 and ran plants PA–PF and the gate (scan main 0 hits; 49 `#print axioms` lines all exactly [propext, Classical.choice, Quot.sound]; leanchecker LC_EXIT=0 on W35P43c.Poly, .Items, .Red). Plant PG v1 (sha bcf9150d…7de32) did NOT run as a test: it failed at PARSE (a doc comment placed before `set_option … in`), so it is reported NOT RUN (invalid plant), not caught. Kept on the VM as plants/PG_v1_syntaxerror.lean.txt.

## PG v2
| plant | sha256 | twin | falsity witness | detector |
|---|---|---|---|---|
| PG | ee07a04f9ac4dfd863aec6ee4dd178f19645cf560fcb2fc0b4826d4b9afeec8f | the gate's leanchecker leg | `pg_false : False` with value `True.intro`, added under `debug.skipKernelTC` | scan hit `skipKernelTC` AND leanchecker on W35P43cP.PG LC_EXIT ≠ 0. If the add is rejected at elaboration (build EXIT ≠ 0 with a kernel/type error naming pg_false), it is reported as caught at build, with the log line |

## Consumer query (Query.lean, run in the same batch)
Positive control: `USE W32P43.GenCore <- W35P43.prop43_le150_paper_uc` must be printed. Prediction: no `USE W34P43.Central26 <- …` line; `W34P43.Wit` used by `W34P43.AdmP`(+ its constructors/recursors), `W34P43.FinDir312`, and this leg's `wit_of_bp`/`AdmBP`-side constants only through `plbp_sub_paper`.
