#!/bin/bash
# W32-P43 seq.sh: build a list of modules sequentially (as hatch). usage: seq.sh <tag> Mod1 Mod2 ...
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
tag=$1; shift
echo $$ > $Z/runs/seq_$tag.pid
for m in "$@"; do bash $Z/code/build.sh $m b_$(echo $m | tr . _) ${NOOL:-}; tail -3 $Z/logs/b_$(echo $m | tr . _).log | grep -q "EXIT=0" || { echo "STOP at $m" >> $Z/logs/seq_$tag.log; break; }; echo "OK $m" >> $Z/logs/seq_$tag.log; done
echo "SEQDONE $(date -u +%FT%TZ)" >> $Z/logs/seq_$tag.log
rm -f $Z/runs/seq_$tag.pid
