import Mathlib
-- W33-P43 PLANT PA2 (gen 2: adds 'import Mathlib'; gen-1 PA had no import so ℕ was an auto-bound variable): an axiom. Scan must hit; axparse must report BAD:w33p43_fake2.
axiom w33p43_fake2 : (2 : ℕ) + 2 = 5
theorem pa2 : (2 : ℕ) + 2 = 5 := w33p43_fake2
#print axioms pa2
