/- W32-P43 diagnostic 5 (#eval only): for each printed row, its starting corner and the first first-edge index producing it -/
import W32P43.Tab150
namespace W32P43
open W31P43
def where1 (r : Key) : ℤ × ℤ × ℕ :=
  let a := (r.1.headD (0,0,0)).1; let b := (r.1.headD (0,0,0)).2.2
  let es := (edgesFrom tTrue 1 a b).zipIdx
  match es.find? (fun p => ((chainsFrom tTrue (b.toNat+1) p.1).filter (fun c => decide (AdmW c))).any (fun c => (keysOf 150 c).contains r)) with
  | some p => (a, b, p.2) | none => (a, b, 999)
#eval P6n.map where1
