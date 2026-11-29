#!/bin/bash
# W32-P43 gate.sh (fresh, adapted from W31-P43 gate.sh): scan + #print axioms (exactly-three check per theorem) + leanchecker
set -u
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43; T=/home/hatch/workspace/theorem-r-campaign
export PATH=/home/brandonmccrary_research2_gmail_c/toolchain/bin:$PATH
LM=""; for d in $T/o5/.lake/packages/*/.lake/build/lib/lean; do LM="$LM:$d"; done
export LEAN_PATH="$Z/build:$T/W31-P43/puiseux_phase1/build$LM" LEAN_NUM_THREADS=2
echo $$ > $Z/runs/gate.pid
cd $Z/lean
RX='\b(sorry|admit|native_decide)\b|^axiom |skipKernelTC|implemented_by|extern'
grep -nE "$RX" W32P43/Tab150.lean W32P43/Final150.lean W32P43/GenP.lean W32P43/Cstar.lean W32P43/Corner.lean W32P43/Conv.lean W32P43/Newton.lean W32P43/Bridge.lean W32P43/K/*.lean > $Z/logs/scan_main.log; echo "SCAN_MAIN_HITS=$(wc -l < $Z/logs/scan_main.log)" | tee -a $Z/logs/scan_main.log
grep -nE "$RX" W32P43P/*.lean > $Z/logs/scan_plants.log; echo "SCAN_PLANT_HITS=$(wc -l < $Z/logs/scan_plants.log)" | tee -a $Z/logs/scan_plants.log
PRIV_CAP_KB=20971520 nice -n 10 python3 $Z/code/cap.py timeout -k 30 1800 lean W32P43/Ax.lean > $Z/logs/ax.log 2>&1; echo "AX_EXIT=$?" | tee -a $Z/logs/ax.log
python3 $Z/code/axparse.py $Z/logs/ax.log | tee $Z/logs/ax_verdict.log
for m in W32P43.Tab150 W32P43.Final150 W32P43.GenP W32P43.Cstar W32P43.Corner W32P43.Conv W32P43.Newton W32P43.Bridge $(cd $Z/lean && ls W32P43/K/*.lean | sed 's/\.lean//; s/\//./g'); do
  { nice -n 10 python3 $Z/code/cap.py timeout -k 30 3600 leanchecker $m; echo "LC_EXIT=$?"; } > $Z/logs/lc_$(echo $m | tr . _).log 2>&1
  echo "$m $(grep LC_EXIT $Z/logs/lc_$(echo $m | tr . _).log)" >> $Z/logs/lc_summary.log
done
echo GATEDONE >> $Z/logs/lc_summary.log
rm -f $Z/runs/gate.pid
