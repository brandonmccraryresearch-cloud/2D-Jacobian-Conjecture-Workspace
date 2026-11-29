#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r15.pid
bash $Z/code/seq.sh fin3 W32P43.Corner
rm -f $Z/runs/r15.pid
