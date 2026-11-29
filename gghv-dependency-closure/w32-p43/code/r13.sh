#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r13.pid
bash $Z/code/seq.sh fin W32P43.Final150 W32P43.GenP W32P43.Corner
rm -f $Z/runs/r13.pid
