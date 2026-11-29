import W32P43b.Own.Root
set_option autoImplicit false
open Polynomial W32P43.Own
namespace W32P43bP
variable {K : Type*} [Field K]
-- PLANT QS
theorem qs [IsAlgClosed K] [CharZero K] : RamBoundN K := by
  sorry
#print axioms qs
end W32P43bP
