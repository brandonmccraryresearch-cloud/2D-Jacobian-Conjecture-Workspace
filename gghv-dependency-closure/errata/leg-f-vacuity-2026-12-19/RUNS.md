# W-LF full kernel runs (2026-12-19, ~19:30–19:52 CST)
Tool: math-olympiad lean_check.py, Lean v4.34.0, flock heavy.lock, RSS watchdog, leanchecker --fresh (full replay incl. imports), NOT --quick.
| Run | File sha256 | lean rc | lean wall | peak RSS | leanchecker rc / wall / RSS | errors | sorry | verdict |
|---|---|---|---|---|---|---|---|---|
| S1 f_discharge_lp_s6 (s1_all.lean) | e0c17f0a71ad18032ecbdce75b309b662c5cdd25cb6006299d525f702f74d4a2 | 0 | 26.1 s | 3040 MB | 0 / 709.0 s / 3032 MB | 0 | no | PASS |
| S2 prop329_of_data (s2_all.lean) | c6c315c99cad9c6ecb6e4b0cad8db5c55a22801f537335aa887126d5851ad39b | 0 | 38.1 s | 2748 MB | 0 / 514.2 s / 2567 MB | 0 | no | PASS |
All checked theorems (S1: kt_Fpoly_one_coeff, kt_Fpoly_x_coeff, f_discharge_lp_s6_h_inconsistent, f_discharge_lp_s6_hyps_inconsistent, f_discharge_lp_s6; S2: kt_bracket_GR, prop329_of_data_hfin_false, prop329_of_data_hyps_inconsistent, prop329_of_data, plus prop329_84_of_data, remark331_of_data, llc_84_excluded_of_data printed) depend only on [propext, Classical.choice, Quot.sound].
