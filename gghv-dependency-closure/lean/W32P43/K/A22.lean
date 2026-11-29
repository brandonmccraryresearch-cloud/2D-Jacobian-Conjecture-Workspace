/- W32-P43: kernel check, <=150 corner-sequence keys, starting corners (22,b) (light b), condition (4) deleted. -/
import W32P43.Tab150
import Mathlib.Tactic.IntervalCases
namespace W32P43
open W31P43
theorem kb_22_23 : (chainsAB tTrue 22 23).all (keysOKs 150) = true := by decide +kernel
theorem kb_22_24 : (chainsAB tTrue 22 24).all (keysOKs 150) = true := by decide +kernel
theorem kb_22_25 : (chainsAB tTrue 22 25).all (keysOKs 150) = true := by decide +kernel
theorem kb_22_26 : (chainsAB tTrue 22 26).all (keysOKs 150) = true := by decide +kernel
theorem kb_22_27 : (chainsAB tTrue 22 27).all (keysOKs 150) = true := by decide +kernel
theorem kb_22_28 : (chainsAB tTrue 22 28).all (keysOKs 150) = true := by decide +kernel
end W32P43
