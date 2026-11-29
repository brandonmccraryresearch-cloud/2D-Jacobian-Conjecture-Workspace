#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r14.pid
CAP_KB=8388608 TMO=900 bash $Z/code/build.sh W32P43.DiagG b_W32P43_DiagG noolean
grep -q '^EXIT=0' $Z/logs/b_W32P43_DiagG.log && bash $Z/code/seq.sh fin2 W32P43.GenP W32P43.Corner
rm -f $Z/runs/r14.pid
