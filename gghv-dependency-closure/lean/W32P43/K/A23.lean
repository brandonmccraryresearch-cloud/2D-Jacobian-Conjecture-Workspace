/- W32-P43: kernel check, <=150 corner-sequence keys, starting corners (23,b) (light b), condition (4) deleted. -/
import W32P43.Tab150
import Mathlib.Tactic.IntervalCases
namespace W32P43
open W31P43
theorem kb_23_24 : (chainsAB tTrue 23 24).all (keysOKs 150) = true := by decide +kernel
theorem kb_23_25 : (chainsAB tTrue 23 25).all (keysOKs 150) = true := by decide +kernel
theorem kb_23_26 : (chainsAB tTrue 23 26).all (keysOKs 150) = true := by decide +kernel
theorem kb_23_27 : (chainsAB tTrue 23 27).all (keysOKs 150) = true := by decide +kernel
end W32P43
