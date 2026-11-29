/-
W35-P43 — W34-V1 caveat: [GGV2] is in characteristic 0, so the named premise `FinDir312` and its two
consumers are restated with `[CharZero K]`.  `FinDir312c K` is `W34P43.FinDir312 K` restricted to
char-0 fields; the consumers are the W34 kernel theorems specialised (a restriction, not a new proof).
Any discharge of the premise must target `FinDir312c` (char 0), never the any-field `FinDir312`.
-/
import W34P43.Paper

set_option autoImplicit false

namespace W35P43
open W32P43 W33P43 W34P43

/-- **NAMED PREMISE (char 0)** [GGV2] Prop "finitas direcciones" at ℓ = 1, l = 1, for char-0 `K`. -/
def FinDir312c (K : Type*) [Field K] [CharZero K] : Prop := FinDir312 K

/-- `PLpaper ⊆ PLabs` over char-0 fields, conditional on `FinDir312c K` (kernel). -/
theorem plPaper_sub_plabs_c {K : Type*} [Field K] [CharZero K] (hF : FinDir312c K) :
    ∀ a b : ℤ, PLpaper K a b → PLabs a b :=
  plPaper_sub_plabs hF

/-- `GenCore K PLabs` from the paper predicate, char 0, conditional on `FinDir312c K` (kernel). -/
theorem genCore_abs_of_paper_c {K : Type*} [Field K] [CharZero K] (hF : FinDir312c K)
    (hG : GenCore K (PLpaper K)) : GenCore K PLabs :=
  genCore_abs_of_paper hF hG

end W35P43
