#!/bin/bash
# W32-P43 r1: stage + build base modules + Tab150 + Diag (noolean)
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r1.pid
bash $Z/code/stage.sh > $Z/logs/stage.log 2>&1
bash $Z/code/seq.sh base W31P43.Defs W31P43.Dec W31P43.Gen W31P43.Sound W32P43.Tab150
NOOL=noolean bash $Z/code/seq.sh diag W32P43.Diag
echo R1DONE >> $Z/logs/seq_base.log
rm -f $Z/runs/r1.pid
