/- W32-P43: kernel check, <=150 corner-sequence keys, starting corners (20,b) (light b), condition (4) deleted. -/
import W32P43.Tab150
import Mathlib.Tactic.IntervalCases
namespace W32P43
open W31P43
theorem kb_20_21 : (chainsAB tTrue 20 21).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_22 : (chainsAB tTrue 20 22).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_23 : (chainsAB tTrue 20 23).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_24 : (chainsAB tTrue 20 24).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_25 : (chainsAB tTrue 20 25).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_26 : (chainsAB tTrue 20 26).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_27 : (chainsAB tTrue 20 27).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_28 : (chainsAB tTrue 20 28).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_29 : (chainsAB tTrue 20 29).all (keysOKs 150) = true := by decide +kernel
theorem kb_20_30 : (chainsAB tTrue 20 30).all (keysOKs 150) = true := by decide +kernel
end W32P43
