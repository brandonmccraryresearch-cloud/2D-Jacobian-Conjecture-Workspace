/- W32-P43 diagnostic (#eval only; NOT a reported result). -/
import W32P43.Tab150
namespace W32P43
open W31P43
def keysAll (M D : ℤ) : List Key := ((allChains tTrue M).flatMap (keysOf D)).dedup
#eval (allChains tTrue 50).length
#eval (P6.map normKey).dedup.length
#eval P6.all (fun r => decide (r.2.2.2 = max r.2.1 r.2.2.1 * ((r.1.headD (0,0,0)).1 + (r.1.headD (0,0,0)).2.2)))
#eval (keysAll 50 150).length
#eval (keysAll 50 150).filter (fun k => !((P6.map normKey).contains k))
#eval (P6.map normKey).filter (fun k => !((keysAll 50 150).contains k))
#eval (List.range 25).map (fun i => ((i+1 : ℕ), (chainsA tTrue 50 ((i:ℤ)+1)).length))
#eval (allChains tTrue 50).all (keysOK 150 P6C)
#eval (allChains tTrue 50).all (keysOK 150 P6)
