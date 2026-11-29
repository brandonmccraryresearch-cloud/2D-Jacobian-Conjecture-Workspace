/- W32-P43 PLANT PX: converse check for the F2 row ((5,20),(7/5,2)),(3,5) with degree 126 (printed: 125)
under first edge 22 of (5,20). MUST FAIL. -/
import W32P43.Tab150
namespace W32P43P
open W31P43 W32P43
theorem px : ((chainsFrom tTrue 21 ((edgesFrom tTrue 1 5 20).getD 22 dflt)).filter
    (fun c => decide (AdmW c))).any (fun c => (keysOf 150 c).contains ([(5, 1, 20), (7, 5, 2)], 3, 5, 126)) = true := by
  decide +kernel
end W32P43P
