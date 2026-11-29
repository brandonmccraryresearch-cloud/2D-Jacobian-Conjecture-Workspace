#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r11.pid
[ -f $Z/lean/W32P43P/PB2.lean ] && echo "PB2 FILE PRESENT $(sha256sum $Z/lean/W32P43P/PB2.lean)" >> $Z/logs/plants.log
CAP_KB=12582912 bash $Z/code/build.sh W32P43P.PB2 p_PB2 noolean
echo "PB2 $(grep -E '^EXIT=' $Z/logs/p_PB2.log) FALSEMSG=$(grep -c 'is false' $Z/logs/p_PB2.log)" >> $Z/logs/plants.log
rm -f $Z/runs/r11.pid
