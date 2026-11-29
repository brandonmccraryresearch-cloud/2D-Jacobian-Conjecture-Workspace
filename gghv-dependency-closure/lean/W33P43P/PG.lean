-- W33-P43 PLANT PG (FALSE route): the headline proof with PLabs replaced by the unrestricted predicate. Must FAIL.
import W33P43.Cota
open W31P43 W32P43 W33P43
theorem pg {K : Type*} [Field K] (hG : GenCore K (fun _ _ => True))
    {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete (fun _ _ => True) c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey := by
  obtain ⟨c, k, m, n, hc, ha, hmn, hd⟩ := hG P Q hPQ
  by_cases h150 : 150 < max P.totalDegree Q.totalDegree
  · exact Or.inl h150
  · right
    exact ⟨c, k, m, n, hc, hmn, hd,
      gghv_le150_of_not21 (fun _ _ => True) not_plabs_2_1 c hc ha hmn (by omega)⟩
