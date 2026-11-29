-- W33-P43 PLANT PB3 (FALSE): slopes {(0,1),(2,0)} = {1}. Must FAIL.
import W33P43.NewtonPair
open W32P43 W33P43
theorem pb3 : Newton.slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) = {1} := by
  ext γ
  rw [Newton.mem_slopes, isSlope_pair pts_ne, Finset.mem_singleton]
  simp only [Newton.lin]; push_cast
  constructor <;> intro h <;> linarith
