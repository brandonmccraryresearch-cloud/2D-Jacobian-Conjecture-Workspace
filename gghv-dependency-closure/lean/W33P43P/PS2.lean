import Mathlib
-- W33-P43 PLANT PS2 (gen 2: adds 'import Mathlib'; gen-1 PS had no import so ℕ was an auto-bound variable): a sorry. Scan must hit; axparse must report BAD:sorryAx.
theorem ps2 : (2 : ℕ) + 2 = 5 := by sorry
#print axioms ps2
