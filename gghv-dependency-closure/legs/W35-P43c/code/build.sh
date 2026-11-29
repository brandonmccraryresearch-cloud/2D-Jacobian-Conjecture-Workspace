#!/bin/bash
# W35-P43c build.sh (fresh copy adapted from W34-P43): build one module as hatch. usage: build.sh <Mod.Path> <tag> [noolean]
set -u
Z=/home/hatch/workspace/theorem-r-campaign/W35-P43c; T=/home/hatch/workspace/theorem-r-campaign
case "$1" in W35P43c.*) SRC=$Z/lean; BLD=$Z/build;; W35P43cP.*) SRC=$Z/plants; BLD=$Z/plants/build;; *) echo "refuse: $1"; exit 2;; esac
export PATH=/home/brandonmccrary_research2_gmail_c/toolchain/bin:$PATH
LM=""; for d in $T/o5/.lake/packages/*/.lake/build/lib/lean; do LM="$LM:$d"; done
export LEAN_PATH="$Z/build:$T/W35-P43/build:$T/W34-P43/build:$T/W33-P43/build:$T/W32-P43/build:$T/W31-P43/puiseux_phase1/build:$T/W14-ZAR/build_full$LM" LEAN_NUM_THREADS=2
F=$SRC/$(echo $1 | tr . /).lean; O=$BLD/$(echo $1 | tr . /).olean
[ -f "$F" ] || { echo "no file $F"; exit 2; }
mkdir -p $(dirname $O) $Z/logs $Z/runs
echo $$ > $Z/runs/$2.pid
AV=$(df -B1 --output=avail / | tail -1)
if [ "$AV" -lt 12000000000 ]; then echo "DISK LOW $AV - not launching" > $Z/logs/$2.log; rm -f $Z/runs/$2.pid; exit 3; fi
{ echo "START $(date -u +%FT%TZ) mod=$1 sha=$(sha256sum $F | cut -c1-64) df=$AV"
  if [ "${3:-}" = noolean ]; then OUT=(); else OUT=(-o $O); fi
  cd $SRC && PRIV_CAP_KB=${CAP_KB:-12582912} nice -n 10 python3 $Z/code/cap.py timeout -k 30 ${TMO:-3600} lean $F "${OUT[@]}"
  echo "EXIT=$?"; echo "END $(date -u +%FT%TZ)"; } > $Z/logs/$2.log 2>&1
touch $Z/runs/$2.done
rm -f $Z/runs/$2.pid
