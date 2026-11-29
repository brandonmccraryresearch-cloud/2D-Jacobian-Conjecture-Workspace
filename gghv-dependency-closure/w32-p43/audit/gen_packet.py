#!/usr/bin/env python3
# W32-P43 outside-audit packet generator (frozen with the packet and key; NOT SENT).
# Builds a uniformly formatted list of items "Lean definition text <-> printed source location" from the
# actual Lean files, then applies PLANTED truth-changing mismatches to some items and harmless DECOY
# rewrites to others. Writes PACKET.md (for a verifier) and ANSWER_KEY.json (sealed; sha256 recorded).
import json, re, os, hashlib
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.join(H, '..', 'lean')
defs = open(os.path.join(R, 'W31P43', 'Defs.lean')).read()
tab = open(os.path.join(R, 'W32P43', 'Tab150.lean')).read()
cor = open(os.path.join(R, 'W32P43', 'Corner.lean')).read()
def grab(src, start, end_marker='\n\n'):
    i = src.index(start); j = src.index(end_marker, i); return src[i:j].strip()
ITEMS = [
 ('inI', grab(defs, 'def inI'), '[GGV5] §2, the interval I = ](1,-1),(1,0)] of directions'),
 ('dlt', grab(defs, 'def dlt'), '[GGV1] Def. of the counterclockwise order on intervals of directions (1401.1784 TeX ~l.360)'),
 ('Ed.Mu3', grab(defs, 'def Mu3'), '[GGV5] Def "valid edges" condition (3) (1708.07936 TeX §2.1, after l.409)'),
 ('Ed.Valid', grab(defs, 'def Valid'), '[GGV5] Def "valid edges" (1)-(4)'),
 ('Ed.Simple', grab(defs, 'def Simple'), '[GGV5] Def "valid edges", last sentence (simple edges)'),
 ('Ed.gmax', grab(defs, 'def gmax'), '[GGV5] definition of gamma_max (§2.2 "The children of a valid edge", l.601ff)'),
 ('Ed.AdmG', grab(defs, 'def AdmG'), '[GGV5] Def "admisible" (§2.2)'),
 ('Ed.Gen', grab(defs, 'def Gen'), '[GGV5] Def "generated" (§2.2)'),
 ('Final', grab(defs, 'def Final'), '[GGV5] Def "final corner"'),
 ('Child', grab(defs, 'def Child'), '[GGV5] Def "child" (§2.3, l.865ff)'),
 ('Complete', grab(defs, 'def Complete'), '[GGV5] Def "complete chain" (§2.3)'),
 ('Adm', grab(defs, 'def Adm (c'), '[GGV5] Def "cond div" (TeX l.1287)'),
 ('MNk', grab(defs, 'def MNk'), '[GGV5] Def "mn families" (TeX l.1500)'),
 ('P6 (rows 23-34)', grab(tab, '    -- length 2 (TeX', '\n    -- length 3') + '\n' + grab(tab, '    -- length 3', ' ]\n') + ' ]', '[GGV5] §6 tables (TeX ll.1844-1871): length-2 and length-3 chains'),
 ('P6 (rows 14-22)', grab(tab, '    -- length 1 (TeX', '\n    -- length 2'), '[GGV5] §6 table (TeX ll.1824-1838): length-1 chains'),
 ('pllcStep', grab(cor, 'def pllcStep'), '[GGV5] Algorithm "GetPossibleLastLowerCorners" (§1)'),
]
PLANTS = {  # item -> (old, new, what changes)
 'MNk': ('1 ≤ k ∧ k * F.b < F.l * F.b - F.a', '1 ≤ k ∧ k * F.b ≤ F.l * F.b - F.a', 'strict < weakened to ≤ in k ∈ I(A)'),
 'Final': ('A.l * A.b - A.a > A.b', 'A.l * A.b - A.a ≥ A.b', 'final-corner inequality l − a/b > 1 weakened to ≥'),
 'P6 (rows 23-34)': ('([(12,1,36), (21,4,9), (12,4,5)], 2, 3, 144)', '([(12,1,36), (21,4,9), (13,4,5)], 2, 3, 144)', 'printed corner (12/4,5) changed to (13/4,5)'),
 'pllcStep': ('ρ ≤ ρ * a + σ * b', 'ρ < ρ * a + σ * b', 'v_{ρ,σ}(a,b) ≥ ρ made strict'),
}
DECOYS = {  # item -> (old, new) harmless rewrites that do NOT change truth
 'inI': ('0 < p.1 ∧ p.2 ≤ 0 ∧ 0 < p.1 + p.2', 'p.2 ≤ 0 ∧ 0 < p.1 ∧ p.1 + p.2 > 0'),
 'Complete': ('Chained PL c.es c.fin ∧ Final c.fin', 'Final c.fin ∧ Chained PL c.es c.fin'),
}
out = ['# W32-P43 faithfulness audit packet (FROZEN, NOT SENT)', '',
       'For each item: a Lean definition and the printed source it claims to transcribe. For each item,',
       'answer FAITHFUL or NOT FAITHFUL, and if not, say exactly which clause differs and how.',
       'Sources: arXiv:1708.07936 ([GGV5]), arXiv:1401.1784 ([GGV1]), arXiv:1605.09430 ([GGV2]), free arXiv TeX.',
       'Some items may contain deliberate errors. Formatting is uniform; do not infer anything from layout.', '']
key = {}
for n, (name, txt, src) in enumerate(ITEMS, 1):
    t = txt
    if name in PLANTS:
        o, w, why = PLANTS[name]; assert o in t, (name, o); t = t.replace(o, w); key[name] = {'item': n, 'verdict': 'NOT FAITHFUL (PLANT)', 'change': why, 'original': o, 'planted': w}
    elif name in DECOYS:
        o, w = DECOYS[name]; assert o in t, (name, o); t = t.replace(o, w); key[name] = {'item': n, 'verdict': 'FAITHFUL (DECOY rewrite, truth unchanged)', 'original': o, 'shown': w}
    else:
        key[name] = {'item': n, 'verdict': 'FAITHFUL (per W31 M6 reading B; unaudited)'}
    out += ['## Item %d — `%s`' % (n, name), '', 'Printed source: ' + src, '', '```lean', t, '```', '']
open(os.path.join(H, 'PACKET.md'), 'w').write('\n'.join(out))
open(os.path.join(H, 'ANSWER_KEY.json'), 'w').write(json.dumps(key, indent=1, ensure_ascii=False))
for f in ['PACKET.md', 'ANSWER_KEY.json', 'gen_packet.py']:
    print(hashlib.sha256(open(os.path.join(H, f), 'rb').read()).hexdigest(), f)
