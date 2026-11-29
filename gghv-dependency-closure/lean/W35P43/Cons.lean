/-
W35-P43 — consumer of the `FinDir312c` discharge: `prop43_le150_paper` with the `FinDir312`
premise removed (char 0, `K : Type`).  The only premise left is `GenCore K (PLpaper K)` (P1 reading).
FRESH CODE.
-/
import W35P43.Close

set_option autoImplicit false

namespace W35P43
open W31P43 W32P43 W33P43 W34P43

/-- **[GGHV] Prop 4.3 ≤ 150 form, paper predicate, `FinDir312` discharged** (kernel, char 0). -/
theorem prop43_le150_paper_uc {K : Type} [Field K] [CharZero K] (hG : GenCore K (PLpaper K))
    {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey :=
  prop43_le150_paper (finDir312c_holds K) hG hPQ

end W35P43
