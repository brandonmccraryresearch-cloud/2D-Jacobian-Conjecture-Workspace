#!/usr/bin/env python3
# W32-P43 genK v3. Light starting corners (a,b): one theorem kb_a_b per (a,b), grouped per a in K/A<a>.
# Heavy (>=10 chains at M=50, Diag2): module K/H<a>_<b>, one theorem per first edge (index i < L, L from Diag4),
# combined by chainsAB_all_of + all_of_getD.  Check = keysOKs 150 (printed key, or C* key with C* shape).
import os, glob
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'W32P43', 'K')
os.makedirs(D, exist_ok=True)
for f in glob.glob(os.path.join(D, '*.lean')): os.remove(f)
HEAVY = {(6,30):40,(8,32):46,(8,40):57,(9,27):45,(9,36):56,(10,30):53,(10,40):62,(12,30):20,(12,36):66}
hdr = ['import W32P43.Tab150', 'import Mathlib.Tactic.IntervalCases', 'namespace W32P43', 'open W31P43']
mods = []
for a in range(1, 25):
    L = ['/- W32-P43: kernel check, <=150 corner-sequence keys, starting corners (%d,b) (light b), condition (4) deleted. -/' % a] + hdr
    for b in range(a + 1, 50 - a + 1):
        if (a, b) not in HEAVY:
            L.append('theorem kb_%d_%d : (chainsAB tTrue %d %d).all (keysOKs 150) = true := by decide +kernel' % (a, b, a, b))
    L.append('end W32P43')
    open(os.path.join(D, 'A%d.lean' % a), 'w').write('\n'.join(L) + '\n'); mods.append('A%d' % a)
for (a, b), n in HEAVY.items():
    L = ['/- W32-P43: kernel check, <=150 corner-sequence keys, starting corner (%d,%d), split by first edge (%d edges). -/' % (a, b, n)] + hdr
    L.append('theorem kl_%d_%d : (edgesFrom tTrue 1 %d %d).length = %d := by decide +kernel' % (a, b, a, b, n))
    for i in range(n):
        L.append('theorem ke_%d_%d_%d : (chainsFrom tTrue %d ((edgesFrom tTrue 1 %d %d).getD %d dflt)).all (chk 150) = true := by decide +kernel' % (a, b, i, b + 1, a, b, i))
    L.append('theorem kb_%d_%d : (chainsAB tTrue %d %d).all (keysOKs 150) = true := by' % (a, b, a, b))
    L.append('  refine chainsAB_all_of (all_of_getD _ dflt _ (fun i hi => ?_))')
    L.append('  rw [kl_%d_%d] at hi' % (a, b))
    L.append('  interval_cases i')
    L.append('  exacts [%s]' % ', '.join('ke_%d_%d_%d' % (a, b, i) for i in range(n)))
    L.append('end W32P43')
    open(os.path.join(D, 'H%d_%d.lean' % (a, b)), 'w').write('\n'.join(L) + '\n'); mods.append('H%d_%d' % (a, b))
print(' '.join(mods))
