-- W33-P43 PLANT PB1 (FALSE): the face of {(0,1),(2,0)} at γ = 1 has two points. Must FAIL.
import W33P43.NewtonPair
open W32P43 W33P43
theorem pb1 : Newton.IsSlope ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) 1 := by
  rw [isSlope_pair pts_ne]; simp only [Newton.lin]; norm_num
