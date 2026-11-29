-- W33-P43 PLANT PB2 (FALSE): 1 ∈ slopes {(0,1),(2,0)}. Must FAIL.
import W33P43.NewtonPair
open W32P43 W33P43
theorem pb2 : (1 : ℚ) ∈ Newton.slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) := by
  rw [Newton.mem_slopes, isSlope_pair pts_ne]; simp only [Newton.lin]; norm_num
