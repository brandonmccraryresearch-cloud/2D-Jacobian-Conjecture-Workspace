/- W32-P43 PLANT PB3 (PREREG ADDENDUM 2): 1 is NOT a slope of {(0,1),(2,0)} (the slope is 1/2). MUST FAIL with decide-false. -/
import W32P43.Newton
namespace W32P43P
theorem pb3 : W32P43.Newton.slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) = {1} := by decide +kernel
end W32P43P
