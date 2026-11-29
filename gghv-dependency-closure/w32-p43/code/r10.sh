#!/bin/bash
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
echo $$ > $Z/runs/r10.pid
bash $Z/code/seq.sh conv W32P43.Conv
rm -f $Z/runs/r10.pid
