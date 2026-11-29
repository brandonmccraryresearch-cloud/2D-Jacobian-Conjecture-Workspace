/-
W32-P43, the reported <=150 theorems (corner-sequence keys).  FRESH CODE.
`gghv_le150`: for ANY predicate `PL` in the place of condition (4) of [GGV5] Def "valid edges", every
admissible complete chain and every `(m,n) ∈ MN_k(final)` with `max(m,n)·v₁₁(A₀) ≤ 150` gives a key
(corner sequence, m, n, max deg) that is one of the 34 printed [GGV5] §6 rows or the C* key.
-/
import W31P43.Sound
import Mathlib.Tactic.IntervalCases
import W32P43.K.A1
import W32P43.K.A2
import W32P43.K.A3
import W32P43.K.A4
import W32P43.K.A5
import W32P43.K.A6
import W32P43.K.A7
import W32P43.K.A8
import W32P43.K.A9
import W32P43.K.A10
import W32P43.K.A11
import W32P43.K.A12
import W32P43.K.A13
import W32P43.K.A14
import W32P43.K.A15
import W32P43.K.A16
import W32P43.K.A17
import W32P43.K.A18
import W32P43.K.A19
import W32P43.K.A20
import W32P43.K.A21
import W32P43.K.A22
import W32P43.K.A23
import W32P43.K.A24
import W32P43.K.H6_30
import W32P43.K.H8_32
import W32P43.K.H8_40
import W32P43.K.H9_27
import W32P43.K.H9_36
import W32P43.K.H10_30
import W32P43.K.H10_40
import W32P43.K.H12_30
import W32P43.K.H12_36

set_option autoImplicit false

namespace W32P43
open W31P43

theorem mem_chainsAB {PL : ℤ → ℤ → Prop} {c : Ch} (hc : Complete PL c) (ha : Adm c) :
    c ∈ chainsAB tTrue c.a0 c.b0 ∧ 1 ≤ c.a0 ∧ c.a0 < c.b0 := by
  obtain ⟨hv, hch, hF, e0, he0, hl0⟩ := hc
  obtain ⟨es, F⟩ := c
  cases es with
  | nil => simp at he0
  | cons e rest =>
    simp only [List.head?_cons, Option.some.injEq] at he0
    subst he0
    have hve : e.Valid PL := hv e (by simp)
    obtain ⟨-, ha1, -, -, -, -, -, -, hlt, -⟩ := (show e.Valid PL from hve)
    rw [hl0] at hlt
    have hA : (⟨e :: rest, F⟩ : Ch).a0 = e.a := rfl
    have hB : (⟨e :: rest, F⟩ : Ch).b0 = e.b := rfl
    rw [hA, hB]
    refine ⟨?_, ha1, by omega⟩
    unfold chainsAB
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true (admW_of_adm ha)⟩
    simp only [List.mem_flatMap]
    refine ⟨e, ?_, ?_⟩
    · have := mem_edgesFrom hve
      rw [hl0] at this
      exact this
    · exact mem_chainsFrom F hF rest e _ hch hv (by omega)

theorem key_mem {c : Ch} {Dmax : ℤ} (hok : keysOKs Dmax c = true)
    (hF : 1 ≤ c.fin.a ∧ 1 ≤ c.fin.b) (hv : 0 < c.v11) {k m n : ℤ} (hmn : MNk c.fin k m n)
    (hd : max m n * c.v11 ≤ Dmax) :
    ((corners c).map geo, m, n, max m n * c.v11) ∈ P6n ∨
      (((corners c).map geo, m, n, max m n * c.v11) = CstarN ∧ cstShape c = true) := by
  obtain ⟨k1, k2, k3, m1, n1, mn, heq⟩ := hmn
  unfold keysOKs at hok
  rw [List.all_eq_true] at hok
  have hk : k ∈ irange 1 (c.fin.l * c.fin.b) := by
    refine mem_irange.mpr ⟨k1, ?_⟩
    have : k ≤ k * c.fin.b := by nlinarith
    linarith
  have hok2 := hok k hk
  rw [List.all_eq_true] at hok2
  have hm : m ∈ irange 2 (Dmax / c.v11) := by
    refine mem_irange.mpr ⟨by omega, Int.le_ediv_of_mul_le hv ?_⟩
    have : m * c.v11 ≤ max m n * c.v11 := Int.mul_le_mul_of_nonneg_right (le_max_left m n) hv.le
    linarith
  have h3 := hok2 m hm
  have hden : 0 < c.fin.b * c.fin.l - c.fin.a - c.fin.b * k := by linarith
  have hn : k * (m * c.fin.b - 1) / (c.fin.b * c.fin.l - c.fin.a - c.fin.b * k) = n := by
    have : k * (m * c.fin.b - 1) = n * (c.fin.b * c.fin.l - c.fin.a - c.fin.b * k) := by
      linear_combination heq
    rw [this, Int.mul_ediv_cancel _ (ne_of_gt hden)]
  rw [hn] at h3
  have hP : MNk c.fin k m n ∧ max m n * c.v11 ≤ Dmax := ⟨⟨k1, k2, k3, m1, n1, mn, heq⟩, hd⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    beq_iff_eq] at h3
  rcases h3 with h3 | h3 | h3
  · exact absurd hP h3
  · exact Or.inl (List.mem_of_elem_eq_true h3)
  · exact Or.inr h3

theorem all_b_1 (b : ℤ) (h1 : 2 ≤ b) (h2 : b ≤ 49) :
    (chainsAB tTrue 1 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_1_2, kb_1_3, kb_1_4, kb_1_5, kb_1_6, kb_1_7, kb_1_8, kb_1_9, kb_1_10, kb_1_11, kb_1_12, kb_1_13, kb_1_14, kb_1_15, kb_1_16, kb_1_17, kb_1_18, kb_1_19, kb_1_20, kb_1_21, kb_1_22, kb_1_23, kb_1_24, kb_1_25, kb_1_26, kb_1_27, kb_1_28, kb_1_29, kb_1_30, kb_1_31, kb_1_32, kb_1_33, kb_1_34, kb_1_35, kb_1_36, kb_1_37, kb_1_38, kb_1_39, kb_1_40, kb_1_41, kb_1_42, kb_1_43, kb_1_44, kb_1_45, kb_1_46, kb_1_47, kb_1_48, kb_1_49]

theorem all_b_2 (b : ℤ) (h1 : 3 ≤ b) (h2 : b ≤ 48) :
    (chainsAB tTrue 2 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_2_3, kb_2_4, kb_2_5, kb_2_6, kb_2_7, kb_2_8, kb_2_9, kb_2_10, kb_2_11, kb_2_12, kb_2_13, kb_2_14, kb_2_15, kb_2_16, kb_2_17, kb_2_18, kb_2_19, kb_2_20, kb_2_21, kb_2_22, kb_2_23, kb_2_24, kb_2_25, kb_2_26, kb_2_27, kb_2_28, kb_2_29, kb_2_30, kb_2_31, kb_2_32, kb_2_33, kb_2_34, kb_2_35, kb_2_36, kb_2_37, kb_2_38, kb_2_39, kb_2_40, kb_2_41, kb_2_42, kb_2_43, kb_2_44, kb_2_45, kb_2_46, kb_2_47, kb_2_48]

theorem all_b_3 (b : ℤ) (h1 : 4 ≤ b) (h2 : b ≤ 47) :
    (chainsAB tTrue 3 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_3_4, kb_3_5, kb_3_6, kb_3_7, kb_3_8, kb_3_9, kb_3_10, kb_3_11, kb_3_12, kb_3_13, kb_3_14, kb_3_15, kb_3_16, kb_3_17, kb_3_18, kb_3_19, kb_3_20, kb_3_21, kb_3_22, kb_3_23, kb_3_24, kb_3_25, kb_3_26, kb_3_27, kb_3_28, kb_3_29, kb_3_30, kb_3_31, kb_3_32, kb_3_33, kb_3_34, kb_3_35, kb_3_36, kb_3_37, kb_3_38, kb_3_39, kb_3_40, kb_3_41, kb_3_42, kb_3_43, kb_3_44, kb_3_45, kb_3_46, kb_3_47]

theorem all_b_4 (b : ℤ) (h1 : 5 ≤ b) (h2 : b ≤ 46) :
    (chainsAB tTrue 4 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_4_5, kb_4_6, kb_4_7, kb_4_8, kb_4_9, kb_4_10, kb_4_11, kb_4_12, kb_4_13, kb_4_14, kb_4_15, kb_4_16, kb_4_17, kb_4_18, kb_4_19, kb_4_20, kb_4_21, kb_4_22, kb_4_23, kb_4_24, kb_4_25, kb_4_26, kb_4_27, kb_4_28, kb_4_29, kb_4_30, kb_4_31, kb_4_32, kb_4_33, kb_4_34, kb_4_35, kb_4_36, kb_4_37, kb_4_38, kb_4_39, kb_4_40, kb_4_41, kb_4_42, kb_4_43, kb_4_44, kb_4_45, kb_4_46]

theorem all_b_5 (b : ℤ) (h1 : 6 ≤ b) (h2 : b ≤ 45) :
    (chainsAB tTrue 5 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_5_6, kb_5_7, kb_5_8, kb_5_9, kb_5_10, kb_5_11, kb_5_12, kb_5_13, kb_5_14, kb_5_15, kb_5_16, kb_5_17, kb_5_18, kb_5_19, kb_5_20, kb_5_21, kb_5_22, kb_5_23, kb_5_24, kb_5_25, kb_5_26, kb_5_27, kb_5_28, kb_5_29, kb_5_30, kb_5_31, kb_5_32, kb_5_33, kb_5_34, kb_5_35, kb_5_36, kb_5_37, kb_5_38, kb_5_39, kb_5_40, kb_5_41, kb_5_42, kb_5_43, kb_5_44, kb_5_45]

theorem all_b_6 (b : ℤ) (h1 : 7 ≤ b) (h2 : b ≤ 44) :
    (chainsAB tTrue 6 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_6_7, kb_6_8, kb_6_9, kb_6_10, kb_6_11, kb_6_12, kb_6_13, kb_6_14, kb_6_15, kb_6_16, kb_6_17, kb_6_18, kb_6_19, kb_6_20, kb_6_21, kb_6_22, kb_6_23, kb_6_24, kb_6_25, kb_6_26, kb_6_27, kb_6_28, kb_6_29, kb_6_30, kb_6_31, kb_6_32, kb_6_33, kb_6_34, kb_6_35, kb_6_36, kb_6_37, kb_6_38, kb_6_39, kb_6_40, kb_6_41, kb_6_42, kb_6_43, kb_6_44]

theorem all_b_7 (b : ℤ) (h1 : 8 ≤ b) (h2 : b ≤ 43) :
    (chainsAB tTrue 7 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_7_8, kb_7_9, kb_7_10, kb_7_11, kb_7_12, kb_7_13, kb_7_14, kb_7_15, kb_7_16, kb_7_17, kb_7_18, kb_7_19, kb_7_20, kb_7_21, kb_7_22, kb_7_23, kb_7_24, kb_7_25, kb_7_26, kb_7_27, kb_7_28, kb_7_29, kb_7_30, kb_7_31, kb_7_32, kb_7_33, kb_7_34, kb_7_35, kb_7_36, kb_7_37, kb_7_38, kb_7_39, kb_7_40, kb_7_41, kb_7_42, kb_7_43]

theorem all_b_8 (b : ℤ) (h1 : 9 ≤ b) (h2 : b ≤ 42) :
    (chainsAB tTrue 8 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_8_9, kb_8_10, kb_8_11, kb_8_12, kb_8_13, kb_8_14, kb_8_15, kb_8_16, kb_8_17, kb_8_18, kb_8_19, kb_8_20, kb_8_21, kb_8_22, kb_8_23, kb_8_24, kb_8_25, kb_8_26, kb_8_27, kb_8_28, kb_8_29, kb_8_30, kb_8_31, kb_8_32, kb_8_33, kb_8_34, kb_8_35, kb_8_36, kb_8_37, kb_8_38, kb_8_39, kb_8_40, kb_8_41, kb_8_42]

theorem all_b_9 (b : ℤ) (h1 : 10 ≤ b) (h2 : b ≤ 41) :
    (chainsAB tTrue 9 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_9_10, kb_9_11, kb_9_12, kb_9_13, kb_9_14, kb_9_15, kb_9_16, kb_9_17, kb_9_18, kb_9_19, kb_9_20, kb_9_21, kb_9_22, kb_9_23, kb_9_24, kb_9_25, kb_9_26, kb_9_27, kb_9_28, kb_9_29, kb_9_30, kb_9_31, kb_9_32, kb_9_33, kb_9_34, kb_9_35, kb_9_36, kb_9_37, kb_9_38, kb_9_39, kb_9_40, kb_9_41]

theorem all_b_10 (b : ℤ) (h1 : 11 ≤ b) (h2 : b ≤ 40) :
    (chainsAB tTrue 10 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_10_11, kb_10_12, kb_10_13, kb_10_14, kb_10_15, kb_10_16, kb_10_17, kb_10_18, kb_10_19, kb_10_20, kb_10_21, kb_10_22, kb_10_23, kb_10_24, kb_10_25, kb_10_26, kb_10_27, kb_10_28, kb_10_29, kb_10_30, kb_10_31, kb_10_32, kb_10_33, kb_10_34, kb_10_35, kb_10_36, kb_10_37, kb_10_38, kb_10_39, kb_10_40]

theorem all_b_11 (b : ℤ) (h1 : 12 ≤ b) (h2 : b ≤ 39) :
    (chainsAB tTrue 11 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_11_12, kb_11_13, kb_11_14, kb_11_15, kb_11_16, kb_11_17, kb_11_18, kb_11_19, kb_11_20, kb_11_21, kb_11_22, kb_11_23, kb_11_24, kb_11_25, kb_11_26, kb_11_27, kb_11_28, kb_11_29, kb_11_30, kb_11_31, kb_11_32, kb_11_33, kb_11_34, kb_11_35, kb_11_36, kb_11_37, kb_11_38, kb_11_39]

theorem all_b_12 (b : ℤ) (h1 : 13 ≤ b) (h2 : b ≤ 38) :
    (chainsAB tTrue 12 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_12_13, kb_12_14, kb_12_15, kb_12_16, kb_12_17, kb_12_18, kb_12_19, kb_12_20, kb_12_21, kb_12_22, kb_12_23, kb_12_24, kb_12_25, kb_12_26, kb_12_27, kb_12_28, kb_12_29, kb_12_30, kb_12_31, kb_12_32, kb_12_33, kb_12_34, kb_12_35, kb_12_36, kb_12_37, kb_12_38]

theorem all_b_13 (b : ℤ) (h1 : 14 ≤ b) (h2 : b ≤ 37) :
    (chainsAB tTrue 13 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_13_14, kb_13_15, kb_13_16, kb_13_17, kb_13_18, kb_13_19, kb_13_20, kb_13_21, kb_13_22, kb_13_23, kb_13_24, kb_13_25, kb_13_26, kb_13_27, kb_13_28, kb_13_29, kb_13_30, kb_13_31, kb_13_32, kb_13_33, kb_13_34, kb_13_35, kb_13_36, kb_13_37]

theorem all_b_14 (b : ℤ) (h1 : 15 ≤ b) (h2 : b ≤ 36) :
    (chainsAB tTrue 14 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_14_15, kb_14_16, kb_14_17, kb_14_18, kb_14_19, kb_14_20, kb_14_21, kb_14_22, kb_14_23, kb_14_24, kb_14_25, kb_14_26, kb_14_27, kb_14_28, kb_14_29, kb_14_30, kb_14_31, kb_14_32, kb_14_33, kb_14_34, kb_14_35, kb_14_36]

theorem all_b_15 (b : ℤ) (h1 : 16 ≤ b) (h2 : b ≤ 35) :
    (chainsAB tTrue 15 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_15_16, kb_15_17, kb_15_18, kb_15_19, kb_15_20, kb_15_21, kb_15_22, kb_15_23, kb_15_24, kb_15_25, kb_15_26, kb_15_27, kb_15_28, kb_15_29, kb_15_30, kb_15_31, kb_15_32, kb_15_33, kb_15_34, kb_15_35]

theorem all_b_16 (b : ℤ) (h1 : 17 ≤ b) (h2 : b ≤ 34) :
    (chainsAB tTrue 16 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_16_17, kb_16_18, kb_16_19, kb_16_20, kb_16_21, kb_16_22, kb_16_23, kb_16_24, kb_16_25, kb_16_26, kb_16_27, kb_16_28, kb_16_29, kb_16_30, kb_16_31, kb_16_32, kb_16_33, kb_16_34]

theorem all_b_17 (b : ℤ) (h1 : 18 ≤ b) (h2 : b ≤ 33) :
    (chainsAB tTrue 17 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_17_18, kb_17_19, kb_17_20, kb_17_21, kb_17_22, kb_17_23, kb_17_24, kb_17_25, kb_17_26, kb_17_27, kb_17_28, kb_17_29, kb_17_30, kb_17_31, kb_17_32, kb_17_33]

theorem all_b_18 (b : ℤ) (h1 : 19 ≤ b) (h2 : b ≤ 32) :
    (chainsAB tTrue 18 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_18_19, kb_18_20, kb_18_21, kb_18_22, kb_18_23, kb_18_24, kb_18_25, kb_18_26, kb_18_27, kb_18_28, kb_18_29, kb_18_30, kb_18_31, kb_18_32]

theorem all_b_19 (b : ℤ) (h1 : 20 ≤ b) (h2 : b ≤ 31) :
    (chainsAB tTrue 19 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_19_20, kb_19_21, kb_19_22, kb_19_23, kb_19_24, kb_19_25, kb_19_26, kb_19_27, kb_19_28, kb_19_29, kb_19_30, kb_19_31]

theorem all_b_20 (b : ℤ) (h1 : 21 ≤ b) (h2 : b ≤ 30) :
    (chainsAB tTrue 20 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_20_21, kb_20_22, kb_20_23, kb_20_24, kb_20_25, kb_20_26, kb_20_27, kb_20_28, kb_20_29, kb_20_30]

theorem all_b_21 (b : ℤ) (h1 : 22 ≤ b) (h2 : b ≤ 29) :
    (chainsAB tTrue 21 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_21_22, kb_21_23, kb_21_24, kb_21_25, kb_21_26, kb_21_27, kb_21_28, kb_21_29]

theorem all_b_22 (b : ℤ) (h1 : 23 ≤ b) (h2 : b ≤ 28) :
    (chainsAB tTrue 22 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_22_23, kb_22_24, kb_22_25, kb_22_26, kb_22_27, kb_22_28]

theorem all_b_23 (b : ℤ) (h1 : 24 ≤ b) (h2 : b ≤ 27) :
    (chainsAB tTrue 23 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_23_24, kb_23_25, kb_23_26, kb_23_27]

theorem all_b_24 (b : ℤ) (h1 : 25 ≤ b) (h2 : b ≤ 26) :
    (chainsAB tTrue 24 b).all (keysOKs 150) = true := by
  interval_cases b
  exacts [kb_24_25, kb_24_26]

theorem all_ab (a b : ℤ) (h1 : 1 ≤ a) (h2 : a < b) (h3 : a + b ≤ 50) :
    (chainsAB tTrue a b).all (keysOKs 150) = true := by
  have ha : a ≤ 24 := by omega
  interval_cases a
  exacts [all_b_1 b (by omega) (by omega), all_b_2 b (by omega) (by omega), all_b_3 b (by omega) (by omega), all_b_4 b (by omega) (by omega), all_b_5 b (by omega) (by omega), all_b_6 b (by omega) (by omega), all_b_7 b (by omega) (by omega), all_b_8 b (by omega) (by omega), all_b_9 b (by omega) (by omega), all_b_10 b (by omega) (by omega), all_b_11 b (by omega) (by omega), all_b_12 b (by omega) (by omega), all_b_13 b (by omega) (by omega), all_b_14 b (by omega) (by omega), all_b_15 b (by omega) (by omega), all_b_16 b (by omega) (by omega), all_b_17 b (by omega) (by omega), all_b_18 b (by omega) (by omega), all_b_19 b (by omega) (by omega), all_b_20 b (by omega) (by omega), all_b_21 b (by omega) (by omega), all_b_22 b (by omega) (by omega), all_b_23 b (by omega) (by omega), all_b_24 b (by omega) (by omega)]

theorem max_ge_three' {m n : ℤ} (hm : 1 < m) (hn : 1 < n) (h : Int.gcd m n = 1) : 3 ≤ max m n := by
  by_contra hc
  push Not at hc
  have h1 : m = 2 := by have := le_max_left m n; omega
  have h2 : n = 2 := by have := le_max_right m n; omega
  subst h1; subst h2
  exact absurd h (by decide)

/-- **[GGV5] ≤150 completeness, condition (4) not used.** For any predicate `PL` in the place of
condition (4): an admissible complete chain `c` and `(m,n) ∈ MN_k(𝒜_{j+1})` with
`max(m,n)·v₁₁(A₀) ≤ 150` give a corner-sequence key that is one of the 34 printed [GGV5] §6 rows, or
it is the C* key `((7,21),(12≀4,5)),(2,3),84` AND every edge of `c` has `l = 1`, `A' = (2,1)`. -/
theorem gghv_le150 (PL : ℤ → ℤ → Prop) (c : Ch) (hc : Complete PL c) (hadm : Adm c)
    {k m n : ℤ} (hmn : MNk c.fin k m n) (hd : max m n * c.v11 ≤ 150) :
    ((corners c).map geo, m, n, max m n * c.v11) ∈ P6.map normKey ∨
      (((corners c).map geo, m, n, max m n * c.v11) = normKey CstarKey ∧
        ∀ e ∈ c.es, e.l = 1 ∧ e.a' = 2 ∧ e.b' = 1) := by
  have hmx : 3 ≤ max m n := max_ge_three' hmn.2.2.2.1 hmn.2.2.2.2.1 hmn.2.2.2.2.2.1
  obtain ⟨hmem, h1, h2⟩ := mem_chainsAB hc hadm
  have hpos : 0 < c.v11 := by
    have : c.v11 = c.a0 + c.b0 := rfl
    omega
  have hM : c.v11 ≤ 50 := by nlinarith
  have hab : c.a0 + c.b0 ≤ 50 := hM
  have hok : keysOKs 150 c = true :=
    List.all_eq_true.mp (all_ab c.a0 c.b0 h1 h2 hab) c hmem
  rw [P6n_eq, CstarN_eq]
  rcases key_mem hok (chained_fin _ _ hc.2.1) hpos hmn hd with h | ⟨h, hs⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, fun e he => ?_⟩
    have := List.all_eq_true.1 hs e he
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

/-- the C* alternative needs `PL 2 1` (condition (4) at the first edge's `A' = (2,1)`) -/
theorem gghv_le150_of_not21 (PL : ℤ → ℤ → Prop) (h21 : ¬ PL 2 1) (c : Ch) (hc : Complete PL c)
    (hadm : Adm c) {k m n : ℤ} (hmn : MNk c.fin k m n) (hd : max m n * c.v11 ≤ 150) :
    ((corners c).map geo, m, n, max m n * c.v11) ∈ P6.map normKey := by
  rcases gghv_le150 PL c hc hadm hmn hd with h | ⟨-, hs⟩
  · exact h
  · obtain ⟨hv, -, -, e0, he0, -⟩ := hc
    have hmem : e0 ∈ c.es := List.mem_of_mem_head? he0
    obtain ⟨hl, ha, hb⟩ := hs e0 hmem
    have := (hv e0 hmem).2.2.2.2.2.2.2.2.2.2.2 hl (by omega)
    rw [ha, hb] at this
    exact absurd this h21

/-- the same, with the C* key excluded by hypothesis: the key is one of the 34 printed rows. -/
theorem gghv_le150_noCstar (PL : ℤ → ℤ → Prop) (c : Ch) (hc : Complete PL c) (hadm : Adm c)
    {k m n : ℤ} (hmn : MNk c.fin k m n) (hd : max m n * c.v11 ≤ 150)
    (hC : ((corners c).map geo, m, n, max m n * c.v11) ≠ normKey CstarKey) :
    ((corners c).map geo, m, n, max m n * c.v11) ∈ P6.map normKey := by
  rcases gghv_le150 PL c hc hadm hmn hd with h | ⟨h, -⟩
  · exact h
  · exact absurd h hC

/-! ### the C* chain: non-vacuity, and exactly where condition (4) enters -/

/-- the C* chain `((7,21),(2,1)) → (12≀4,5)` -/
def cst : Ch := ⟨[⟨1, 7, 21, 2, 1⟩], ⟨12, 4, 5⟩⟩

/-- C* is an admissible complete chain producing the C* key, for every `PL` with `PL 2 1`; condition
(4) at `A' = (2,1)` is its ONLY use of `PL`. -/
theorem cst_ok (PL : ℤ → ℤ → Prop) (h21 : PL 2 1) :
    Complete PL cst ∧ Adm cst ∧ MNk cst.fin 1 2 3 ∧ max 2 3 * cst.v11 = 84 ∧
      ((corners cst).map geo, (2 : ℤ), (3 : ℤ), max 2 3 * cst.v11) = normKey CstarKey := by
  have v1 : (⟨1, 7, 21, 2, 1⟩ : Ed).Valid PL := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, (by decide : ∃ μ, Ed.Mu3 ⟨1, 7, 21, 2, 1⟩ μ), fun _ _ => h21⟩
  have hgen : (⟨1, 7, 21, 2, 1⟩ : Ed).Gen ⟨12, 4, 5⟩ := by decide
  have hadm : Adm cst := by
    intro h hh i hi hhi
    simp only [cst, List.length_cons, List.length_nil] at hh hi
    omega
  refine ⟨⟨?_, hgen, by decide, ⟨_, rfl, rfl⟩⟩, hadm, by decide, by decide, by decide⟩
  intro x hx
  simp only [cst, List.mem_singleton] at hx
  rw [hx]; exact v1

/-- conversely, if `PL 2 1` fails (as for the true PLLC: [GGV5] TeX l.1818 says `(2,1) ∉ PLLC`),
the C* chain is not complete — this is the [GGV5] exclusion of C*, through condition (4) only. -/
theorem cst_needs_PL (PL : ℤ → ℤ → Prop) (h : Complete PL cst) : PL 2 1 := by
  have hv := h.1 ⟨1, 7, 21, 2, 1⟩ (by simp [cst])
  exact hv.2.2.2.2.2.2.2.2.2.2.2 rfl (by decide)

end W32P43
