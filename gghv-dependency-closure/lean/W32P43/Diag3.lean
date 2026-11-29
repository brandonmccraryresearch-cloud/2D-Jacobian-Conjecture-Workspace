/- W32-P43 diagnostic 3 (#eval only): first edges and per-edge chain counts for heavy (a,b) -/
import W32P43.Tab150
namespace W32P43
open W31P43
def H : List (ℤ × ℤ) := [(6,30),(8,32),(8,40),(9,27),(9,36),(10,30),(10,40),(12,30),(12,36),(6,18),(6,24),(6,36),(6,42),(9,24),(8,24),(8,28),(10,25)]
#eval H.map (fun ab => (ab, (edgesFrom tTrue 1 ab.1 ab.2).map (fun e => ((e.l, e.a, e.b, e.a', e.b'), (chainsFrom tTrue (ab.2.toNat+1) e).length))))
