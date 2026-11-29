#!/bin/bash
# W32-P43 stage.sh: copy W31-P43 Phase A sources (read-only source) into W32-P43 and verify sha against local copies list
set -u
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43; S=/home/hatch/workspace/theorem-r-campaign/W31-P43
mkdir -p $Z/lean/W31P43 $Z/build $Z/logs $Z/runs
for f in Defs Dec Gen Sound; do cp $S/lean/W31P43/$f.lean $Z/lean/W31P43/$f.lean; done
sha256sum $Z/lean/W31P43/*.lean
