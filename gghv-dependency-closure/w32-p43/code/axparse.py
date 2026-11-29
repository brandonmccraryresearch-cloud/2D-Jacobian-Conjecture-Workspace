#!/usr/bin/env python3
# W32-P43 axparse: per-theorem verdict from `#print axioms` output: EXACT3 iff the set is exactly
# {propext, Classical.choice, Quot.sound}; NONE if "does not depend on any axioms"; else SUBSET / BAD:<names>.
import re, sys
txt = open(sys.argv[1]).read()
E = {'propext', 'Classical.choice', 'Quot.sound'}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt):
    s = {x.strip() for x in m.group(2).replace('\n', ' ').split(',') if x.strip()}
    v = 'EXACT3' if s == E else ('SUBSET' if s < E else 'BAD:' + ','.join(sorted(s - E)))
    print(m.group(1), v, sorted(s))
for m in re.finditer(r"'([^']+)' does not depend on any axioms", txt):
    print(m.group(1), 'NONE', [])
