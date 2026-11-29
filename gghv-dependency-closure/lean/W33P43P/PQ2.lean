import Mathlib
-- W33-P43 PLANT PQ2 (gen 2: adds 'import Mathlib'; gen-1 PQ had no import so ℕ was an auto-bound variable) (FALSE): the cota bound at st = (25,20) (ℕ data). Must FAIL with "is false".
theorem pq2 : (20 : ℕ) ≤ (25 - 20 - 1) ^ 2 := by decide
