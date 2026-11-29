/- W32-P43 PLANT PB2 (PREREG ADDENDUM 1): 1 is NOT a slope of {(0,1),(2,0)} (the slope is 1/2). MUST FAIL with decide-false. -/
import W32P43.Newton
namespace W32P43P
theorem pb2 : (1 : ℚ) ∈ W32P43.Newton.slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) := by decide +kernel
end W32P43P
