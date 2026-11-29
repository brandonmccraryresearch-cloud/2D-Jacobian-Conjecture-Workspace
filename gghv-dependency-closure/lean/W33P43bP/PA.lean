-- W33-P43b PLANT PA (planted axiom). Expected: scan hit + `w33p43b_fake` in #print axioms (axparse BAD).
import W33P43b.Own.Puis
axiom w33p43b_fake : ∀ (K : Type) [Field K], W33P43b.Own.PSub K = ⊤
theorem w33p43b_pa (K : Type) [Field K] : W33P43b.Own.PSub K = ⊤ := w33p43b_fake K
#print axioms w33p43b_pa
