/- W32-P43 diagnostic 4 (#eval only): number of first edges for heavy (a,b); edge index of the PF chain -/
import W32P43.Tab150
namespace W32P43
open W31P43
#eval [(6,30),(8,32),(8,40),(9,27),(9,36),(10,30),(10,40),(12,30),(12,36)].map (fun (ab : ℤ × ℤ) => (ab, (edgesFrom tTrue 1 ab.1 ab.2).length))
#eval ((edgesFrom tTrue 1 9 36).zipIdx.filter (fun p => ((chainsFrom tTrue 37 p.1).filter (fun c => decide (AdmW c))).any (fun c => (corners c).map geo == [(9,1,36),(17,9,4)]))).map (·.2)
#eval ((edgesFrom tTrue 1 5 20).zipIdx).map (fun p => (p.2, (p.1.a', p.1.b'), ((chainsFrom tTrue 21 p.1).filter (fun c => decide (AdmW c))).map (fun c => (corners c).map geo)))
