# W32-P43 pre-registration (written 2026-11-29 ~02:25Z, BEFORE any W32-P43 Lean build, #eval, or result)

Leg W32-P43 (wave 32, Theorem R campaign). Fixed now, never widened. Any later change is an
ADDENDUM with its own timestamp and sha256 and is disclosed as such in REPORT.md.

## Gate (every reported theorem)
- G1 build EXIT=0 (log line `EXIT=0`) for every reported module.
- G2 `#print axioms` of every REPORTED theorem prints exactly `[propext, Classical.choice, Quot.sound]`
  (all three, nothing else). Helpers may print a strict subset (not reported). Any other name
  (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, user axiom) = FAIL. An EMPTY list or a strict
  subset on a REPORTED theorem = FAIL (F-438); never padded with Classical.em — such a theorem is
  re-classified as a helper and paired with a reported theorem that uses it.
- G3 forbidden-token scan over reported .lean files, regex
  `\b(sorry|admit|native_decide)\b|^axiom |skipKernelTC|implemented_by|extern|debug.skipKernelTC`
  → 0 hits.
- G4 `leanchecker <module>` EXIT=0 for each reported module.
- G5 non-vacuity: each reported implication whose hypotheses could be empty has a witness
  (≤150 table: a concrete chain producing a printed key; B1: a concrete polynomial with a root
  whose face has ≥ 2 points; GEN: hypotheses are premises — the report states that GEN/CstarLink
  are NOT shown satisfiable and why).
- Plant gate checks every plant file exists on the VM before building (F-476) and fails loudly.

## Row key for the ≤150 list (design fixed now)
A row is keyed by the FULL corner sequence (A₀, A₁, …, A_{j+1}) (each corner (a≀l,b) normalised to the
geometric point (a/g, l/g, b), g = gcd(a,l)), plus (m,n) and max(m,n)·v₁₁(A₀) — exactly the columns
of the printed [GGV5] §6 tables (arXiv:1708.07936 TeX ll.1792–1871; family rows take the corners
from the §5 family tables ll.1669–1717). The W31 key (A₀,m,n,deg) merges different chains and is
why W31's PD could not fail.

## Plants (each its own module under lean/W32P43P/)
- **PD (redesigned dropped-premise variant).** `(chainsA tTrue 50 7).all (keysOK 150 P6) = true`
  by `decide +kernel`, i.e. the a=7 ≤150 check with the C* key NOT allowed (C*-exclusion premise
  dropped, conclusion "key ∈ printed 34" kept). CAUGHT iff build EXIT≠0 with a decide failure
  message (case-insensitive match of `decide` or `evaluates to false` or `type mismatch`) and no
  theorem produced. MISSED (= the generator does not produce C*, or the key is wrong) otherwise.
  If the a=7 kernel check must be split by b-blocks for memory, PD runs on the block containing b=21
  with the same table and the same criterion (stated now, not post hoc).
- **PF (planted deleted printed row).** The a=9 check (block containing b=36) against P6 ++ [C*key]
  with the row ((9,36),(17/9,4)),(3,2),135 DELETED. CAUGHT iff build EXIT≠0 with a decide failure
  message as above.
- **PX (planted false converse row).** The converse check "printed row ∈ keys produced from its
  starting corner" for the F2 row ((5,20),(7/5,2)),(3,5) with degree 126 instead of 125. CAUGHT iff
  EXIT≠0 with a decide failure message.
- **PS (planted sorry).** Copy of a reported theorem closed by `sorry`. CAUGHT iff the scan flags it
  AND `#print axioms` lists `sorryAx`.
- **PA (planted axiom).** A theorem using `axiom w32p43_fake : False`. CAUGHT iff `#print axioms`
  lists `w32p43_fake` AND the scan flags `^axiom `.
- **PE (exactly-three gate check, F-438).** A theorem with NO axioms (`theorem pe : 1 + 1 = 2 := rfl`)
  run through the same axiom-gate script. CAUGHT iff the gate script marks it NOT exactly-three.
- **PB (B1 combinatorial plant).** For the support of f = y² − x (points (0,1),(2,0)), the claim
  "the face at γ = 1 has ≥ 2 points" by `decide`. CAUGHT iff EXIT≠0 with a decide failure message.
  (The true face is at γ = 1/2.)

A plant counts as CAUGHT only under its criterion above. Plant results are reported verbatim.

## Faithfulness-audit packet (item 6)
At least 3 planted mismatches; key sealed by sha256 written into this leg's log BEFORE the packet
README is finalised; packet NOT sent (choice of verifier is Brandon's).

## ADDENDUM 1 (2026-11-29T03:07:08Z, before any PB2 result)
PB (face card form) did NOT give a decide-false verdict: the kernel reduction got stuck on the Finset-over-ℚ
Decidable instance ("did not reduce to isTrue or isFalse"). That is NOT a catch; PB is recorded INCONCLUSIVE.
Replacement PB2 (same falsity, in the form the reported witness uses):
`(1 : ℚ) ∈ slopes {(0,1),(2,0)}` by decide +kernel. CAUGHT iff EXIT≠0 with "proved that the proposition … is false".
Also: PF uses first-edge block 51 of (9,36) (the block Diag5 found producing the deleted row), per the summary's
first-edge split; detector unchanged.

## ADDENDUM 2 (2026-11-29T03:08:31Z, before any PB3 result)
PB2 also got stuck (Finset.decidableMem instance did not reduce) — INCONCLUSIVE, not a catch.
PB3 uses EXACTLY the reported witness's form with the wrong value:
`slopes {(0,1),(2,0)} = {1}` by decide +kernel. CAUGHT iff EXIT≠0 with "is false". If PB3 also gets stuck,
the Newton plant is recorded NOT ACHIEVED (lesson), and the witness itself is re-checked by leanchecker.
