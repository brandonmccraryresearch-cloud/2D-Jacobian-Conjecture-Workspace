# W32-P43 outside-audit packet — W31 faithfulness table (Lean Defs ↔ printed [GGV5])

**STATUS: FROZEN, NOT SENT.** Nothing here has been sent to anyone. Choosing an outside verifier (and whether
to send at all) is **Brandon's call**; no Gemini-family model is assumed. This leg made no outside contact.

Contents (frozen together; sha256 in `SEALS.sha256`, recorded 2026-11-29T02:56:02Z before this README was finalised):
- `PACKET.md` — 16 items, each a Lean definition from the W31-P43 / W32-P43 tree with the printed source it claims to
  transcribe ([GGV5] arXiv:1708.07936; [GGV1] arXiv:1401.1784). The verifier answers FAITHFUL / NOT FAITHFUL per item.
- `ANSWER_KEY.json` — SEALED answer key. Do NOT give it to the verifier. 4 planted truth-changing mismatches
  (≥3 required) and 2 harmless decoy rewrites; the other 10 items are the unaudited W31 M6 reading (grade B).
- `gen_packet.py` — the generator (reads the real Lean files, applies the plants/decoys, writes packet + key).

Scoring rule (fixed now): the audit counts only if the verifier flags all 4 plants with the right clause and flags
neither decoy as a truth change. Any further NOT FAITHFUL verdict on an unplanted item is a real finding against the
W31 M6 table and must be checked locally before any grade change. Passing lifts the M6 reading from B toward
B/I2 (outside, independent) — it does not prove Prop 4.3.
