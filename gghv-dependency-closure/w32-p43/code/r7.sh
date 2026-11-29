#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r7.pid
NOOL=noolean bash $Z/code/seq.sh diag5 W32P43.Diag5
rm -f $Z/runs/r7.pid
