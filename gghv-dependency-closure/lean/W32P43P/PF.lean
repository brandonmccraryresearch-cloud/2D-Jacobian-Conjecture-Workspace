/- W32-P43 PLANT PF: the (9,36) check (first-edge block 51, the block producing the row) against the
printed table with the row ((9,36),(17/9,4)),(3,2),135 DELETED. MUST FAIL. -/
import W32P43.Tab150
namespace W32P43P
open W31P43 W32P43
def P6nF : List Key := P6n.erase ([(9, 1, 36), (17, 9, 4)], 3, 2, 135)
def keysOKsF (Dmax : ℤ) (c : Ch) : Bool :=
  let F := c.fin
  (irange 1 (F.l * F.b)).all fun k =>
    (irange 2 (Dmax / c.v11)).all fun m =>
      let n := k * (m * F.b - 1) / (F.b * F.l - F.a - F.b * k)
      !(decide (MNk F k m n ∧ max m n * c.v11 ≤ Dmax)) ||
        (P6nF.contains ((corners c).map geo, m, n, max m n * c.v11) ||
          ((((corners c).map geo, m, n, max m n * c.v11) == CstarN) && cstShape c))
theorem pf : (chainsFrom tTrue 37 ((edgesFrom tTrue 1 9 36).getD 51 dflt)).all
    (fun c => !(decide (AdmW c)) || keysOKsF 150 c) = true := by decide +kernel
end W32P43P
