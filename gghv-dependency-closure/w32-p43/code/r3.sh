#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r3.pid
NOOL=noolean bash $Z/code/seq.sh diag3 W32P43.Diag3
rm -f $Z/runs/r3.pid
