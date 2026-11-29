/- W32-P43 PLANT PB: for y^2 - x (points (0,1),(2,0)) claim the face at γ = 1 has >= 2 points (true face: γ = 1/2). MUST FAIL. -/
import W32P43.Newton
namespace W32P43P
theorem pb : 2 ≤ (W32P43.Newton.face ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) 1).card := by decide +kernel
end W32P43P
