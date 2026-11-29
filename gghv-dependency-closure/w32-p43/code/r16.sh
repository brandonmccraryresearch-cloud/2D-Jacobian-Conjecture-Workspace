#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r16.pid
bash $Z/code/seq.sh fin4 W32P43.Corner
grep -q "OK W32P43.Corner" $Z/logs/seq_fin4.log && bash $Z/code/gate.sh
rm -f $Z/runs/r16.pid
