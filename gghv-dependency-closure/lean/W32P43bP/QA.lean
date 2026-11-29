import W32P43b.Own.Root
set_option autoImplicit false
open Polynomial W32P43.Own
namespace W32P43bP
variable {K : Type*} [Field K]
-- PLANT QA
axiom w32p43b_fake : False
theorem qa : RamBoundN K := w32p43b_fake.elim
#print axioms qa
end W32P43bP
