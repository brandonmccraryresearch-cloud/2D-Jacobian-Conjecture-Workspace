/-
W32-P43b — AGREEMENT file (brief items 4–5).  The ONLY W32P43b file that imports the vendored
Cureton tree (`Puiseux`, Apache-2.0, attribution: Cureton's Puiseux formalization, vendored in
gghv-dependency-closure/lean/Puiseux/).  It uses from that tree only the DEFINITIONS
`LaurentSeries.toHahn`, `PuiseuxSeries.subfield`, `PuiseuxSeries` (to state the targets) and the
characterization lemma `PuiseuxSeries.mem_subfield_iff_support` (to recognise membership); NO
root-existence or algebraic-closedness result of Cureton's is used.  Root existence comes from the
OWN theorem `W32P43b.Own.ramBoundN`.
-/
import W32P43b.Own.Final
import Puiseux

set_option autoImplicit false

namespace W32P43.Own

open Polynomial

variable {K : Type*} [Field K]

theorem pn_toHahn (n : ℕ+) (a : LaurentSeries K) : PN (n : ℕ) (LaurentSeries.toHahn K n a) := by
  intro q hq
  have hs : q ∈ (LaurentSeries.toHahn K n a).support := hq
  obtain ⟨k, -, rfl⟩ := HahnSeries.support_embDomain_subset hs
  exact ⟨k, rfl⟩

theorem mem_subfield_of_pn {M : ℕ} (hM : 0 < M) {x : HahnSeries ℚ K} (hx : PN M x) :
    x ∈ PuiseuxSeries.subfield K :=
  (PuiseuxSeries.mem_subfield_iff_support K).2 ⟨⟨M, hM⟩, fun q hq => by
    obtain ⟨k, hk⟩ := hx q hq
    exact ⟨k, by rw [hk]; rfl⟩⟩

theorem pn_of_mem_subfield {x : HahnSeries ℚ K} (hx : x ∈ PuiseuxSeries.subfield K) :
    ∃ M : ℕ, 0 < M ∧ PN M x := by
  obtain ⟨n, hn⟩ := (PuiseuxSeries.mem_subfield_iff_support K).1 hx
  exact ⟨n, n.pos, fun q hq => by obtain ⟨k, hk⟩ := hn q hq; exact ⟨k, hk⟩⟩

/-- **AGREEMENT 1**: the OWN `RamBoundN K` implies Cureton's statement
`PuiseuxSeries.exists_root_mem_subfield` (same hypotheses, same conclusion), with no
algebraic-closedness or characteristic hypothesis on the implication itself. -/
theorem ramBoundN_imp_cureton (h : RamBoundN K) (n : ℕ+) {p : Polynomial (LaurentSeries K)}
    (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0 := by
  have hm : (p.map (LaurentSeries.toHahn K n)).Monic := hp.map _
  have hd : (p.map (LaurentSeries.toHahn K n)).natDegree = p.natDegree := hp.natDegree_map _
  obtain ⟨z, hz, k, hk1, -, hzP⟩ := h n n.pos _ hm (by rw [hd]; exact hdeg)
    (fun i => by rw [coeff_map]; exact pn_toHahn n _)
  exact ⟨z, mem_subfield_of_pn (Nat.mul_pos n.pos hk1) hzP, hz⟩

/-- **OWN root existence in the Puiseux subfield**, statement IDENTICAL to Cureton's
`PuiseuxSeries.exists_root_mem_subfield`, proof through the OWN Newton–Puiseux development. -/
theorem exists_root_mem_subfield [IsAlgClosed K] [CharZero K] (n : ℕ+)
    {p : Polynomial (LaurentSeries K)} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0 :=
  ramBoundN_imp_cureton ramBoundN n hp hdeg

/-- **AGREEMENT 1′**: the OWN theorem and Cureton's theorem state the same proposition. -/
theorem agree_exists_root_mem_subfield [IsAlgClosed K] [CharZero K] :
    (∀ (n : ℕ+) {p : Polynomial (LaurentSeries K)}, p.Monic → 1 ≤ p.natDegree →
      ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0) ↔
    (∀ (n : ℕ+) {p : Polynomial (LaurentSeries K)}, p.Monic → 1 ≤ p.natDegree →
      ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0) :=
  ⟨fun _ n _ hp hd => exists_root_mem_subfield n hp hd,
   fun _ n _ hp hd => PuiseuxSeries.exists_root_mem_subfield n hp hd⟩

/-- **AGREEMENT 2 / brief item 5**: `RamBoundN K` implies that the Puiseux field (Cureton's type
`PuiseuxSeries K`) is algebraically closed. -/
theorem isAlgClosed_of_ramBoundN (h : RamBoundN K) : IsAlgClosed (PuiseuxSeries K) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  let ι : PuiseuxSeries K →+* HahnSeries ℚ K := (PuiseuxSeries.subfield K).subtype
  have hιinj : Function.Injective ι := Subtype.val_injective
  have hmem : ∀ y : PuiseuxSeries K, ι y ∈ PuiseuxSeries.subfield K := fun y => y.2
  let Mi : ℕ → ℕ := fun i => Classical.choose (pn_of_mem_subfield (hmem (p.coeff i)))
  have hMi : ∀ i, 0 < Mi i ∧ PN (Mi i) (ι (p.coeff i)) := fun i =>
    Classical.choose_spec (pn_of_mem_subfield (hmem (p.coeff i)))
  set N : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), Mi i with hN
  have hNpos : 0 < N := Finset.prod_pos fun i _ => (hMi i).1
  have hP : ∀ i, PN N ((p.map ι).coeff i) := by
    intro i
    rw [coeff_map]
    by_cases hi : i < p.natDegree + 1
    · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem Mi (Finset.mem_range.2 hi)
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero, ← hN] at hm; omega
        · exact h0
      rw [← hN] at hm
      rw [hm]
      exact (hMi i).2.mono m hm0
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact PN.zero N
  have hdeg : 1 ≤ (p.map ι).natDegree := by
    rw [hmon.natDegree_map]
    exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)
  obtain ⟨z, hz, n, hn1, -, hzP⟩ := h N hNpos _ (hmon.map ι) hdeg hP
  have hzmem : z ∈ PuiseuxSeries.subfield K := mem_subfield_of_pn (Nat.mul_pos hNpos hn1) hzP
  let y : PuiseuxSeries K := ⟨z, hzmem⟩
  have hy : ι y = z := rfl
  refine ⟨y, hιinj ?_⟩
  rw [map_zero, ← hz, eval_map, ← hy, eval₂_hom]

/-- **OWN algebraic closedness of the Puiseux field** (brief item 5), via the OWN development. -/
theorem isAlgClosed_puiseux [IsAlgClosed K] [CharZero K] : IsAlgClosed (PuiseuxSeries K) :=
  isAlgClosed_of_ramBoundN ramBoundN

end W32P43.Own
