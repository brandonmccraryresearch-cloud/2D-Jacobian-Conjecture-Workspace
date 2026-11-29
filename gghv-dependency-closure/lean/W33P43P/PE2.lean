import Mathlib
-- W33-P43 PLANT PE2 (gen 2: adds 'import Mathlib'; gen-1 PE had no import so ℕ was an auto-bound variable): a theorem with no axioms. axparse must report NONE (not EXACT3).
theorem pe2 : (2 : ℕ) + 2 = 4 := rfl
#print axioms pe2
