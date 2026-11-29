-- W33-P43 PLANT PQ (FALSE): the cota bound at st = (25,20) (ℕ data). Must FAIL with "is false".
theorem pq : (20 : ℕ) ≤ (25 - 20 - 1) ^ 2 := by decide
