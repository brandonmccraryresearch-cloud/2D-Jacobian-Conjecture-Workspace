#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r9.pid
CAP_KB=12582912 bash $Z/code/seq.sh bridge W32P43.Bridge
rm -f $Z/runs/r9.pid
