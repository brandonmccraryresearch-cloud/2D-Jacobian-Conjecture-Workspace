#!/bin/bash
# W32-P43 plants.sh: F-476 existence check, then build each plant (noolean) and record EXIT + key lines
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/plants.pid
for p in PD PF PX PS PA PE PB; do [ -f $Z/lean/W32P43P/$p.lean ] || { echo "PLANT FILE MISSING $p" >> $Z/logs/plants.log; rm -f $Z/runs/plants.pid; exit 4; }; done
echo "ALL PLANT FILES PRESENT $(sha256sum $Z/lean/W32P43P/*.lean | tr '\n' ' ')" >> $Z/logs/plants.log
for p in PD PF PX PS PA PE PB; do
  bash $Z/code/build.sh W32P43P.$p p_$p noolean
  echo "$p $(grep -E '^EXIT=' $Z/logs/p_$p.log) DECIDEMSG=$(grep -ciE 'decide|evaluates to false|type mismatch' $Z/logs/p_$p.log) $(grep -E 'depends on axioms|does not depend' $Z/logs/p_$p.log | tr '\n' ' ')" >> $Z/logs/plants.log
done
python3 $Z/code/axparse.py $Z/logs/p_PE.log >> $Z/logs/plants.log
echo PLANTSDONE >> $Z/logs/plants.log
rm -f $Z/runs/plants.pid
