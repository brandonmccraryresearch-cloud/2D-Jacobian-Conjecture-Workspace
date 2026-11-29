#!/bin/bash
# W35-P43c gate.sh: forbidden-token scan + #print axioms + leanchecker (main modules)
set -u
Z=/home/hatch/workspace/theorem-r-campaign/W35-P43c; T=/home/hatch/workspace/theorem-r-campaign
export PATH=/home/brandonmccrary_research2_gmail_c/toolchain/bin:$PATH
LM=""; for d in $T/o5/.lake/packages/*/.lake/build/lib/lean; do LM="$LM:$d"; done
export LEAN_PATH="$Z/build:$T/W35-P43/build:$T/W34-P43/build:$T/W33-P43/build:$T/W32-P43/build:$T/W31-P43/puiseux_phase1/build:$T/W14-ZAR/build_full$LM" LEAN_NUM_THREADS=2
echo $$ > $Z/runs/gate.pid
RX='\b(sorry|admit|native_decide)\b|^axiom |skipKernelTC|implemented_by|extern'
cd $Z/lean
grep -nE "$RX" W35P43c/*.lean > $Z/logs/scan_main.log; echo "SCAN_MAIN_HITS=$(cat W35P43c/*.lean | grep -cE "$RX")" | tee -a $Z/logs/scan_main.log
cd $Z/plants
grep -nE "$RX" W35P43cP/*.lean > $Z/logs/scan_plants.log; echo "SCAN_PLANT_HITS=$(cat W35P43cP/*.lean | grep -cE "$RX")" | tee -a $Z/logs/scan_plants.log
cd $Z/lean
PRIV_CAP_KB=12582912 nice -n 10 python3 $Z/code/cap.py timeout -k 30 1800 lean W35P43c/Ax.lean > $Z/logs/ax.log 2>&1; echo "AX_EXIT=$?" | tee -a $Z/logs/ax.log
python3 $Z/code/axparse.py $Z/logs/ax.log | tee $Z/logs/ax_verdict.log
: > $Z/logs/lc_summary.log
for m in ${GATE_MODS:-W35P43c.Poly W35P43c.Items W35P43c.Red}; do
  { PRIV_CAP_KB=12582912 nice -n 10 python3 $Z/code/cap.py timeout -k 30 3600 leanchecker $m; echo "LC_EXIT=$?"; } > $Z/logs/lc_$(echo $m | tr . _).log 2>&1
  echo "$m $(grep LC_EXIT $Z/logs/lc_$(echo $m | tr . _).log)" >> $Z/logs/lc_summary.log
done
echo GATEDONE >> $Z/logs/lc_summary.log
touch $Z/runs/gate.done; rm -f $Z/runs/gate.pid
