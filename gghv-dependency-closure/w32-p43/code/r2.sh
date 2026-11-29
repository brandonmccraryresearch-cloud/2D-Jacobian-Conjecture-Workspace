#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r2.pid
NOOL=noolean bash $Z/code/seq.sh diag2 W32P43.Diag2
rm -f $Z/runs/r2.pid
