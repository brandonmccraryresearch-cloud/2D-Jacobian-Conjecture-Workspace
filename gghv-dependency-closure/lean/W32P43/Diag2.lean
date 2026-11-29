/- W32-P43 diagnostic 2 (#eval only): chain counts per starting corner (a,b), M=50 -/
import W32P43.Tab150
namespace W32P43
open W31P43
#eval (List.range 24).map (fun i => let a : ℤ := i+1; (a, (irange (a+1) (50-a)).filterMap (fun b => let n := (chainsAB tTrue a b).length; if n = 0 then none else some (b, n))))
