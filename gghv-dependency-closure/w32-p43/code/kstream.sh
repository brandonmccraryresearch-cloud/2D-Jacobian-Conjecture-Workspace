#!/bin/bash
# W32-P43 kstream.sh: build K/A<a> modules sequentially (as hatch). usage: kstream.sh <tag> a1 a2 ...
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
tag=$1; shift
echo $$ > $Z/runs/ks_$tag.pid
for a in "$@"; do
  MA=$(grep MemAvailable /proc/meminfo | awk '{print $2}')
  while [ "$MA" -lt 30000000 ]; do echo "MEMWAIT $(date -u +%T) $MA" >> $Z/logs/ks_$tag.log; sleep 60; MA=$(grep MemAvailable /proc/meminfo | awk '{print $2}'); done
  CAP_KB=20971520 TMO=7200 bash $Z/code/build.sh W32P43.K.$a k_$a
  echo "$a $(grep -E "EXIT=|PEAK" $Z/logs/k_$a.log | tr '\n' ' ')" >> $Z/logs/ks_$tag.log
done
echo "DONE $(date -u +%FT%TZ)" >> $Z/logs/ks_$tag.log
rm -f $Z/runs/ks_$tag.pid
