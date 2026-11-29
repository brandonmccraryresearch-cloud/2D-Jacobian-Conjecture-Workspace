-- W33-P43 axiom + premise inventory for every reported theorem
import W33P43.PLLC
import W33P43.Bracket
import W33P43.NewtonPair
open W31P43 W32P43 W33P43
#print axioms W33P43.para_la_cota_core
#print axioms W33P43.para_la_cota
#print axioms W33P43.reversed_false
#print axioms W33P43.reach_inv
#print axioms W33P43.cota_abs
#print axioms W33P43.plabs_7_4
#print axioms W33P43.plabs_3_1
#print axioms W33P43.not_plabs_2_1
#print axioms W33P43.cst_excluded_abs
#print axioms W33P43.complete_mono
#print axioms W33P43.genCore_mono
#print axioms W33P43.prop43_le150
#print axioms W33P43.prop43_le150_LL
#print axioms W33P43.prop43_le150_of_sub
#print axioms W33P43.cst_complete_True
#print axioms W33P43.not_cota_reachW
#print axioms W33P43.cstarN_not_printed
#print axioms W33P43.cstarLink_abs
#print axioms W33P43.ce_le150_cstarRoute
#print axioms W33P43.tq
#print axioms W33P43.pllc_sound
#print axioms W33P43.cota_of_pllcComplete
#print axioms W33P43.jac_top
#print axioms W33P43.keller_top_bracket
#print axioms W33P43.keller_weight_ge
#print axioms W33P43.keller_top_needs_ne
#print axioms W33P43.keller_top_witness
#print axioms W33P43.isSlope_pair
#print axioms W33P43.tb1
#print axioms W33P43.tb2
#print axioms W33P43.tb3
-- premise inventory of the headline theorems (full signatures)
set_option pp.all false in
#check @W33P43.prop43_le150
#check @W33P43.prop43_le150_LL
#check @W33P43.prop43_le150_of_sub
#check @W33P43.ce_le150_cstarRoute
#check @W33P43.cota_abs
#check @W33P43.cst_excluded_abs
-- the W32 premises whose (non-)use is inventoried
#print W32P43.EdgeHasRoot
#print W32P43.RamBound
