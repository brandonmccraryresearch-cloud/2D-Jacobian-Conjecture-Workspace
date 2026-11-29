/- W32-P43 PLANT PD (prereg sha 19c31b15…): the a=7, b=21 <=150 check with the C* disjunct DROPPED
(original W31-style check against the 34 printed keys only). MUST FAIL (decide evaluates to false). -/
import W32P43.Tab150
namespace W32P43P
open W31P43 W32P43
theorem pd : (chainsAB tTrue 7 21).all (keysOK 150 P6) = true := by decide +kernel
end W32P43P
