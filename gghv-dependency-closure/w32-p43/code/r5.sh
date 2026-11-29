#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r5.pid
bash $Z/code/seq.sh tab W32P43.Tab150
grep -q "OK W32P43.Tab150" $Z/logs/seq_tab.log && bash $Z/code/kstream.sh hA H12_36 H12_30
rm -f $Z/runs/r5.pid
