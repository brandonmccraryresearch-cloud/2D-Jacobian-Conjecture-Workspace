#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r12.pid
[ -f $Z/lean/W32P43P/PB3.lean ] && echo "PB3 FILE PRESENT $(sha256sum $Z/lean/W32P43P/PB3.lean)" >> $Z/logs/plants.log
CAP_KB=12582912 bash $Z/code/build.sh W32P43P.PB3 p_PB3 noolean
echo "PB3 $(grep -E '^EXIT=' $Z/logs/p_PB3.log) FALSEMSG=$(grep -c 'is false' $Z/logs/p_PB3.log)" >> $Z/logs/plants.log
rm -f $Z/runs/r12.pid
