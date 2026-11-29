#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r8.pid
CAP_KB=12582912 bash $Z/code/seq.sh light2 W32P43.Newton
rm -f $Z/runs/r8.pid
