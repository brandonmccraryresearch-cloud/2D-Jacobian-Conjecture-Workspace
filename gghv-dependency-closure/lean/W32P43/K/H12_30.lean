/- W32-P43: kernel check, <=150 corner-sequence keys, starting corner (12,30), split by first edge (20 edges). -/
import W32P43.Tab150
import Mathlib.Tactic.IntervalCases
namespace W32P43
open W31P43
theorem kl_12_30 : (edgesFrom tTrue 1 12 30).length = 20 := by decide +kernel
theorem ke_12_30_0 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 0 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_1 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 1 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_2 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 2 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_3 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 3 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_4 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 4 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_5 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 5 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_6 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 6 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_7 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 7 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_8 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 8 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_9 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 9 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_10 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 10 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_11 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 11 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_12 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 12 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_13 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 13 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_14 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 14 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_15 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 15 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_16 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 16 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_17 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 17 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_18 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 18 dflt)).all (chk 150) = true := by decide +kernel
theorem ke_12_30_19 : (chainsFrom tTrue 31 ((edgesFrom tTrue 1 12 30).getD 19 dflt)).all (chk 150) = true := by decide +kernel
theorem kb_12_30 : (chainsAB tTrue 12 30).all (keysOKs 150) = true := by
  refine chainsAB_all_of (all_of_getD _ dflt _ (fun i hi => ?_))
  rw [kl_12_30] at hi
  interval_cases i
  exacts [ke_12_30_0, ke_12_30_1, ke_12_30_2, ke_12_30_3, ke_12_30_4, ke_12_30_5, ke_12_30_6, ke_12_30_7, ke_12_30_8, ke_12_30_9, ke_12_30_10, ke_12_30_11, ke_12_30_12, ke_12_30_13, ke_12_30_14, ke_12_30_15, ke_12_30_16, ke_12_30_17, ke_12_30_18, ke_12_30_19]
end W32P43
