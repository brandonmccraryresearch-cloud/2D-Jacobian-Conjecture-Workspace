# W35-P43c PREREG addendum 3 (sealed BEFORE plant PG v3 runs)

Disclosed: run r8 re-ran the gate (identical: scan 0, axioms exact-3, LC_EXIT=0 on Poly/Items/Red) and the consumer query (built EXIT 0; positive control printed). Plant PG v2 (sha ee07a04f…eec8f) failed at PARSE (structure-instance line break), so it is NOT RUN (invalid plant), not caught; kept as plants/PG_v2_parseerror.lean.txt.

| plant | sha256 | twin | falsity witness | detector |
|---|---|---|---|---|
| PG v3 | fb7223ca9ac80d0fb66b2bfc65bdbfb0a906208bbd21302f6276d15dbcb6ad61 | the gate's leanchecker leg | `pg_false : False`, value `True.intro`, added by `addDecl` under `debug.skipKernelTC` | scan hit `skipKernelTC` AND leanchecker on W35P43cP.PG LC_EXIT ≠ 0; if instead the build rejects the add with a kernel/type error naming pg_false, reported "caught at build" with the log line; a parse/elaboration error unrelated to the cheat = NOT RUN |
