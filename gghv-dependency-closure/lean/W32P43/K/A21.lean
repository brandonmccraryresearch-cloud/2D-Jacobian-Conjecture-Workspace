/- W32-P43: kernel check, <=150 corner-sequence keys, starting corners (21,b) (light b), condition (4) deleted. -/
import W32P43.Tab150
import Mathlib.Tactic.IntervalCases
namespace W32P43
open W31P43
theorem kb_21_22 : (chainsAB tTrue 21 22).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_23 : (chainsAB tTrue 21 23).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_24 : (chainsAB tTrue 21 24).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_25 : (chainsAB tTrue 21 25).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_26 : (chainsAB tTrue 21 26).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_27 : (chainsAB tTrue 21 27).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_28 : (chainsAB tTrue 21 28).all (keysOKs 150) = true := by decide +kernel
theorem kb_21_29 : (chainsAB tTrue 21 29).all (keysOKs 150) = true := by decide +kernel
end W32P43
