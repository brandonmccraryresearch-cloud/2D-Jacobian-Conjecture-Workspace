/- W32-P43 PLANT PA: a theorem from a planted axiom. MUST show w32p43_fake AND be flagged by the scan. -/
import W32P43.Tab150
namespace W32P43P
open W32P43
axiom w32p43_fake : False
theorem pa : P6n.length = 35 := w32p43_fake.elim
#print axioms pa
end W32P43P
