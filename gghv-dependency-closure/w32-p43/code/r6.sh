#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r6.pid
CAP_KB=12582912 bash $Z/code/seq.sh light W32P43.Newton
CAP_KB=12582912 bash $Z/code/seq.sh cstar W32P43.Cstar
rm -f $Z/runs/r6.pid
