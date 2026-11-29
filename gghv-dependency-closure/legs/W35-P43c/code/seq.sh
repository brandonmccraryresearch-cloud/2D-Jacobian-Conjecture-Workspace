#!/bin/bash
# W35-P43c seq.sh <tag> [full|plants]: build main modules in order (MODS env), then plants (noolean), then gate.
Z=/home/hatch/workspace/theorem-r-campaign/W35-P43c
echo $$ > $Z/runs/seq.$1.pid
ok=1
for m in ${MODS:-Poly Items Red Ax}; do
  if [ $ok = 1 ]; then
    if [ $m = Ax ]; then bash $Z/code/build.sh W35P43c.$m ax_build noolean; else bash $Z/code/build.sh W35P43c.$m b_$m; fi
    grep -q "^EXIT=0" $Z/logs/$( [ $m = Ax ] && echo ax_build || echo b_$m ).log || ok=0
  fi
done
echo "MAINOK=$ok $(date -u +%FT%TZ)" > $Z/logs/seq_$1.log
if [ "${2:-}" = full ] && [ $ok = 1 ]; then
  for p in ${PLANTS:-PA PB PC PD PE PF}; do bash $Z/code/build.sh W35P43cP.$p p_$p noolean; done
  bash $Z/code/lcplant.sh
  bash $Z/code/gate.sh
fi
echo "SEQDONE $(date -u +%FT%TZ)" >> $Z/logs/seq_$1.log
rm -f $Z/runs/seq.$1.pid
