#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r4.pid
NOOL=noolean bash $Z/code/seq.sh diag4 W32P43.Diag4
rm -f $Z/runs/r4.pid
