#!/bin/bash
# W32-P43 build.sh (fresh): build one module of W32-P43 (as hatch). usage: build.sh <Mod.Path> <log> [noolean]
set -u
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43; T=/home/hatch/workspace/theorem-r-campaign
case "$1" in W31P43.*|W32P43.*|W32P43P.*) ;; *) echo "refuse: $1"; exit 2;; esac
export PATH=/home/brandonmccrary_research2_gmail_c/toolchain/bin:$PATH
LM=""; for d in $T/o5/.lake/packages/*/.lake/build/lib/lean; do LM="$LM:$d"; done
export LEAN_PATH="$Z/build:$T/W31-P43/puiseux_phase1/build$LM" LEAN_NUM_THREADS=2
F=$Z/lean/$(echo $1 | tr . /).lean; O=$Z/build/$(echo $1 | tr . /).olean
mkdir -p $(dirname $O) $Z/logs $Z/runs
echo $$ > $Z/runs/$2.pid
AV=$(df -B1 --output=avail / | tail -1)
if [ "$AV" -lt 12000000000 ]; then echo "DISK LOW $AV - not launching" > $Z/logs/$2.log; rm -f $Z/runs/$2.pid; exit 3; fi
{ echo "START $(date -u +%FT%TZ) mod=$1 sha=$(sha256sum $F | cut -c1-64) df=$AV"
  if [ "${3:-}" = noolean ]; then OUT=(); else OUT=(-o $O); fi
  cd $Z/lean && PRIV_CAP_KB=${CAP_KB:-20971520} nice -n 10 python3 $Z/code/cap.py timeout -k 30 ${TMO:-5400} lean $F "${OUT[@]}"
  echo "EXIT=$?"; echo "END $(date -u +%FT%TZ)"; } > $Z/logs/$2.log 2>&1
rm -f $Z/runs/$2.pid
