#!/bin/bash
# W35-P43c lcplant.sh: build plant PG WITH olean into plants/build, then run leanchecker on it (detector: LC_EXIT != 0)
Z=/home/hatch/workspace/theorem-r-campaign/W35-P43c; T=/home/hatch/workspace/theorem-r-campaign
echo $$ > $Z/runs/lcplant.pid
bash $Z/code/build.sh W35P43cP.PG p_PG
export PATH=/home/brandonmccrary_research2_gmail_c/toolchain/bin:$PATH
LM=""; for d in $T/o5/.lake/packages/*/.lake/build/lib/lean; do LM="$LM:$d"; done
export LEAN_PATH="$Z/plants/build:$Z/build:$T/W35-P43/build:$T/W34-P43/build:$T/W33-P43/build:$T/W32-P43/build:$T/W31-P43/puiseux_phase1/build:$T/W14-ZAR/build_full$LM"
{ PRIV_CAP_KB=12582912 nice -n 10 python3 $Z/code/cap.py timeout -k 30 3600 leanchecker W35P43cP.PG; echo "LC_EXIT=$?"; } > $Z/logs/lc_plant_PG.log 2>&1
touch $Z/runs/lcplant.done; rm -f $Z/runs/lcplant.pid
