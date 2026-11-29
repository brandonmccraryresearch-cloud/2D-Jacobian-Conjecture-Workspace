/-
W32-P43: the converse of the ≤150 check — every one of the 34 printed [GGV5] §6 keys (normalised,
`P6n`) is produced by the condition-(4)-deleted generator from its printed starting corner
(so the printed list and the generator output agree exactly, 34 = 34, plus the C* key).
Each row is checked under the first edge found by the #eval diagnostic Diag5 (index only; the
kernel re-checks everything).
-/
import W32P43.Tab150

set_option autoImplicit false

namespace W32P43
open W31P43

theorem conv_of {a b : ℤ} {i : ℕ} {r : Key} (hi : i < (edgesFrom tTrue 1 a b).length)
    (h : ((chainsFrom tTrue (b.toNat + 1) ((edgesFrom tTrue 1 a b).getD i dflt)).filter
      (fun c => decide (AdmW c))).any (fun c => (keysOf 150 c).contains r) = true) :
    ∃ c ∈ chainsAB tTrue a b, r ∈ keysOf 150 c := by
  rw [List.any_eq_true] at h
  obtain ⟨c, hc, hr⟩ := h
  rw [List.mem_filter] at hc
  refine ⟨c, ?_, List.mem_of_elem_eq_true hr⟩
  unfold chainsAB
  rw [List.mem_filter, List.mem_flatMap]
  refine ⟨⟨_, ?_, hc.1⟩, hc.2⟩
  simpa [List.getD_eq_getElem?_getD, hi] using List.getElem_mem hi

theorem cv_0 : ∃ c ∈ chainsAB tTrue 4 12, ([(4, 1, 12), (7, 4, 3)], 3, 4, 64) ∈ keysOf 150 c :=
  conv_of (i := 12) (by decide +kernel) (by decide +kernel)

theorem cv_1 : ∃ c ∈ chainsAB tTrue 4 12, ([(4, 1, 12), (7, 4, 3)], 5, 7, 112) ∈ keysOf 150 c :=
  conv_of (i := 12) (by decide +kernel) (by decide +kernel)

theorem cv_2 : ∃ c ∈ chainsAB tTrue 5 20, ([(5, 1, 20), (7, 5, 2)], 2, 3, 75) ∈ keysOf 150 c :=
  conv_of (i := 22) (by decide +kernel) (by decide +kernel)

theorem cv_3 : ∃ c ∈ chainsAB tTrue 5 20, ([(5, 1, 20), (7, 5, 2)], 3, 5, 125) ∈ keysOf 150 c :=
  conv_of (i := 22) (by decide +kernel) (by decide +kernel)

theorem cv_4 : ∃ c ∈ chainsAB tTrue 5 20, ([(5, 1, 20), (8, 5, 3)], 3, 2, 75) ∈ keysOf 150 c :=
  conv_of (i := 22) (by decide +kernel) (by decide +kernel)

theorem cv_5 : ∃ c ∈ chainsAB tTrue 6 15, ([(6, 1, 15), (7, 3, 4)], 2, 7, 147) ∈ keysOf 150 c :=
  conv_of (i := 2) (by decide +kernel) (by decide +kernel)

theorem cv_6 : ∃ c ∈ chainsAB tTrue 6 15, ([(6, 1, 15), (8, 3, 5)], 3, 7, 147) ∈ keysOf 150 c :=
  conv_of (i := 2) (by decide +kernel) (by decide +kernel)

theorem cv_7 : ∃ c ∈ chainsAB tTrue 7 21, ([(7, 1, 21), (11, 7, 2)], 2, 3, 84) ∈ keysOf 150 c :=
  conv_of (i := 30) (by decide +kernel) (by decide +kernel)

theorem cv_8 : ∃ c ∈ chainsAB tTrue 7 21, ([(7, 1, 21), (11, 7, 2)], 3, 5, 140) ∈ keysOf 150 c :=
  conv_of (i := 30) (by decide +kernel) (by decide +kernel)

theorem cv_9 : ∃ c ∈ chainsAB tTrue 7 21, ([(7, 1, 21), (13, 7, 3)], 2, 5, 140) ∈ keysOf 150 c :=
  conv_of (i := 30) (by decide +kernel) (by decide +kernel)

theorem cv_10 : ∃ c ∈ chainsAB tTrue 9 24, ([(9, 1, 24), (11, 3, 8)], 2, 3, 99) ∈ keysOf 150 c :=
  conv_of (i := 2) (by decide +kernel) (by decide +kernel)

theorem cv_11 : ∃ c ∈ chainsAB tTrue 8 24, ([(8, 1, 24), (7, 2, 6), (5, 4, 2)], 2, 3, 96) ∈ keysOf 150 c :=
  conv_of (i := 26) (by decide +kernel) (by decide +kernel)

theorem cv_12 : ∃ c ∈ chainsAB tTrue 8 24, ([(8, 1, 24), (7, 2, 6), (19, 8, 3)], 3, 4, 128) ∈ keysOf 150 c :=
  conv_of (i := 26) (by decide +kernel) (by decide +kernel)

theorem cv_13 : ∃ c ∈ chainsAB tTrue 7 35, ([(7, 1, 35), (19, 7, 5)], 2, 3, 126) ∈ keysOf 150 c :=
  conv_of (i := 37) (by decide +kernel) (by decide +kernel)

theorem cv_14 : ∃ c ∈ chainsAB tTrue 7 42, ([(7, 1, 42), (13, 7, 6)], 3, 2, 147) ∈ keysOf 150 c :=
  conv_of (i := 48) (by decide +kernel) (by decide +kernel)

theorem cv_15 : ∃ c ∈ chainsAB tTrue 7 42, ([(7, 1, 42), (13, 7, 6)], 2, 3, 147) ∈ keysOf 150 c :=
  conv_of (i := 48) (by decide +kernel) (by decide +kernel)

theorem cv_16 : ∃ c ∈ chainsAB tTrue 8 28, ([(8, 1, 28), (7, 4, 3)], 3, 4, 144) ∈ keysOf 150 c :=
  conv_of (i := 4) (by decide +kernel) (by decide +kernel)

theorem cv_17 : ∃ c ∈ chainsAB tTrue 8 28, ([(8, 1, 28), (11, 4, 7)], 3, 2, 108) ∈ keysOf 150 c :=
  conv_of (i := 4) (by decide +kernel) (by decide +kernel)

theorem cv_18 : ∃ c ∈ chainsAB tTrue 9 36, ([(9, 1, 36), (17, 9, 4)], 3, 2, 135) ∈ keysOf 150 c :=
  conv_of (i := 51) (by decide +kernel) (by decide +kernel)

theorem cv_19 : ∃ c ∈ chainsAB tTrue 9 36, ([(9, 1, 36), (17, 9, 4)], 2, 3, 135) ∈ keysOf 150 c :=
  conv_of (i := 51) (by decide +kernel) (by decide +kernel)

theorem cv_20 : ∃ c ∈ chainsAB tTrue 11 33, ([(11, 1, 33), (19, 4, 8)], 2, 3, 132) ∈ keysOf 150 c :=
  conv_of (i := 38) (by decide +kernel) (by decide +kernel)

theorem cv_21 : ∃ c ∈ chainsAB tTrue 12 33, ([(12, 1, 33), (11, 3, 8)], 2, 3, 135) ∈ keysOf 150 c :=
  conv_of (i := 2) (by decide +kernel) (by decide +kernel)

theorem cv_22 : ∃ c ∈ chainsAB tTrue 8 32, ([(8, 1, 32), (8, 1, 28), (11, 4, 7)], 3, 2, 120) ∈ keysOf 150 c :=
  conv_of (i := 0) (by decide +kernel) (by decide +kernel)

theorem cv_23 : ∃ c ∈ chainsAB tTrue 8 40, ([(8, 1, 40), (8, 1, 28), (11, 4, 7)], 3, 2, 144) ∈ keysOf 150 c :=
  conv_of (i := 0) (by decide +kernel) (by decide +kernel)

theorem cv_24 : ∃ c ∈ chainsAB tTrue 9 27, ([(9, 1, 27), (9, 1, 24), (11, 3, 8)], 2, 3, 108) ∈ keysOf 150 c :=
  conv_of (i := 0) (by decide +kernel) (by decide +kernel)

theorem cv_25 : ∃ c ∈ chainsAB tTrue 9 36, ([(9, 1, 36), (9, 1, 24), (11, 3, 8)], 2, 3, 135) ∈ keysOf 150 c :=
  conv_of (i := 0) (by decide +kernel) (by decide +kernel)

theorem cv_26 : ∃ c ∈ chainsAB tTrue 10 40, ([(10, 1, 40), (16, 5, 6), (23, 10, 3)], 3, 2, 150) ∈ keysOf 150 c :=
  conv_of (i := 46) (by decide +kernel) (by decide +kernel)

theorem cv_27 : ∃ c ∈ chainsAB tTrue 10 40, ([(10, 1, 40), (18, 5, 8), (8, 5, 3)], 3, 2, 150) ∈ keysOf 150 c :=
  conv_of (i := 46) (by decide +kernel) (by decide +kernel)

theorem cv_28 : ∃ c ∈ chainsAB tTrue 12 30, ([(12, 1, 30), (16, 3, 10), (11, 6, 3)], 3, 2, 126) ∈ keysOf 150 c :=
  conv_of (i := 6) (by decide +kernel) (by decide +kernel)

theorem cv_29 : ∃ c ∈ chainsAB tTrue 12 36, ([(12, 1, 36), (12, 1, 33), (11, 3, 8)], 2, 3, 144) ∈ keysOf 150 c :=
  conv_of (i := 0) (by decide +kernel) (by decide +kernel)

theorem cv_30 : ∃ c ∈ chainsAB tTrue 12 36, ([(12, 1, 36), (9, 1, 24), (11, 3, 8)], 2, 3, 144) ∈ keysOf 150 c :=
  conv_of (i := 46) (by decide +kernel) (by decide +kernel)

theorem cv_31 : ∃ c ∈ chainsAB tTrue 12 36, ([(12, 1, 36), (21, 4, 9), (19, 4, 8)], 2, 3, 144) ∈ keysOf 150 c :=
  conv_of (i := 41) (by decide +kernel) (by decide +kernel)

theorem cv_32 : ∃ c ∈ chainsAB tTrue 12 36, ([(12, 1, 36), (21, 4, 9), (3, 1, 5)], 2, 3, 144) ∈ keysOf 150 c :=
  conv_of (i := 41) (by decide +kernel) (by decide +kernel)

theorem cv_33 : ∃ c ∈ chainsAB tTrue 12 36, ([(12, 1, 36), (12, 1, 30), (16, 3, 10), (11, 6, 3)], 3, 2, 144) ∈ keysOf 150 c :=
  conv_of (i := 0) (by decide +kernel) (by decide +kernel)

/-- **converse**: every printed key is produced by the generator (condition (4) deleted). -/
theorem printed_all_produced : ∀ r ∈ P6n, ∃ a b : ℤ, ∃ c ∈ chainsAB tTrue a b, r ∈ keysOf 150 c := by
  intro r hr
  simp only [P6n, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, cv_0⟩
  · exact ⟨_, _, cv_1⟩
  · exact ⟨_, _, cv_2⟩
  · exact ⟨_, _, cv_3⟩
  · exact ⟨_, _, cv_4⟩
  · exact ⟨_, _, cv_5⟩
  · exact ⟨_, _, cv_6⟩
  · exact ⟨_, _, cv_7⟩
  · exact ⟨_, _, cv_8⟩
  · exact ⟨_, _, cv_9⟩
  · exact ⟨_, _, cv_10⟩
  · exact ⟨_, _, cv_11⟩
  · exact ⟨_, _, cv_12⟩
  · exact ⟨_, _, cv_13⟩
  · exact ⟨_, _, cv_14⟩
  · exact ⟨_, _, cv_15⟩
  · exact ⟨_, _, cv_16⟩
  · exact ⟨_, _, cv_17⟩
  · exact ⟨_, _, cv_18⟩
  · exact ⟨_, _, cv_19⟩
  · exact ⟨_, _, cv_20⟩
  · exact ⟨_, _, cv_21⟩
  · exact ⟨_, _, cv_22⟩
  · exact ⟨_, _, cv_23⟩
  · exact ⟨_, _, cv_24⟩
  · exact ⟨_, _, cv_25⟩
  · exact ⟨_, _, cv_26⟩
  · exact ⟨_, _, cv_27⟩
  · exact ⟨_, _, cv_28⟩
  · exact ⟨_, _, cv_29⟩
  · exact ⟨_, _, cv_30⟩
  · exact ⟨_, _, cv_31⟩
  · exact ⟨_, _, cv_32⟩
  · exact ⟨_, _, cv_33⟩

end W32P43
