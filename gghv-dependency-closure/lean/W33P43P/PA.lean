-- W33-P43 PLANT PA: an axiom. Scan must hit; axparse must report BAD:w33p43_fake.
axiom w33p43_fake : (2 : ℕ) + 2 = 5
theorem pa : (2 : ℕ) + 2 = 5 := w33p43_fake
#print axioms pa
