#!/bin/bash
# W35-P43c launch.sh <tag> [full]: ledger entry BEFORE launch, double-fork seq.sh as hatch, record PID (run as root)
Z=/home/hatch/workspace/theorem-r-campaign/W35-P43c
AV=$(df -B1 --output=avail / | tail -1); MA=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
if [ "$AV" -lt 12000000000 ] || [ "$MA" -lt 15000000 ]; then echo "NOLAUNCH df=$AV mem=$MA"; exit 3; fi
echo "PRE $(date -u +%FT%TZ) seq.sh $1 ${2:-} MODS=${MODS:-default} budget=12GiB-cap(cap.py PRIV_CAP_KB=12582912)<=20GB df=$AV mem=$MA" >> $Z/heavy.txt; chown hatch: $Z/heavy.txt
su - hatch -c "cd $Z && (MODS='${MODS:-}' PLANTS='${PLANTS:-}' setsid nohup bash code/seq.sh $1 ${2:-} > logs/seq_$1.out 2>&1 < /dev/null &)"
sleep 3
P=$(cat $Z/runs/seq.$1.pid 2>/dev/null); echo "seq pid=$P df=$AV mem=$MA"
echo "PID $P $(date -u +%FT%TZ) seq.sh $1 ${2:-}" >> $Z/heavy.txt
