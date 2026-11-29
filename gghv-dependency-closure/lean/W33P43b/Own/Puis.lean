/-
W33-P43b — OWN Puiseux field: our own embedding `K((t)) → HahnSeries ℚ K` (`t ↦ x^{1/N}`), our own
Puiseux subfield `PSub K` (the textbook bounded-denominator definition), our own Puiseux type
`OwnPuiseux K`, the support characterization, root existence with the sharp ramification bound,
and algebraic closedness — all over OUR definitions.
FRESH CODE (Brandon 2026-11-28 21:00 CST, OWN milestone): written from scratch, no code copied from
Cureton's Puiseux formalization, and this file does NOT import the vendored `Puiseux` tree (directly
or transitively; checked by the two G6 import-graph detectors).  Root existence comes from the OWN
W32 development `W32P43.Own.ramBoundN` (module `W32P43b.Own.Root`).
-/
import W32P43b.Own.Root

set_option autoImplicit false

namespace W33P43b.Own

open Polynomial W32P43.Own

/-! ### the exponent map `k ↦ k · N⁻¹` -/

/-- `ℤ →+ ℚ`, `k ↦ k · N⁻¹` -/
def expo (N : ℕ) : ℤ →+ ℚ := (AddMonoidHom.mulRight ((N : ℚ)⁻¹)).comp (Int.castAddHom ℚ)

theorem expo_apply (N : ℕ) (k : ℤ) : expo N k = (k : ℚ) * (N : ℚ)⁻¹ := rfl

theorem expo_le {N : ℕ} (hN : 0 < N) (k l : ℤ) : expo N k ≤ expo N l ↔ k ≤ l := by
  have hc : (0 : ℚ) < (N : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast hN)
  rw [expo_apply, expo_apply]
  constructor
  · intro h
    exact_mod_cast le_of_mul_le_mul_right h hc
  · intro h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hc.le

theorem expo_inj {N : ℕ} (hN : 0 < N) : Function.Injective (expo N) := fun k l h =>
  le_antisymm ((expo_le hN k l).1 h.le) ((expo_le hN l k).1 h.ge)

theorem expo_eq_div (N : ℕ) (k : ℤ) : expo N k = (k : ℚ) / (N : ℚ) := by
  rw [expo_apply, div_eq_mul_inv]

variable (K : Type*) [Field K]

/-! ### the OWN embedding -/

/-- OWN ring embedding `K((t)) →+* HahnSeries ℚ K`, `t ↦ x^{1/N}`. -/
noncomputable def lhom (N : ℕ) (hN : 0 < N) : LaurentSeries K →+* HahnSeries ℚ K :=
  HahnSeries.embDomainRingHom (expo N) (expo_inj hN) (expo_le hN)

/-- the `ℕ+`-indexed version -/
noncomputable def lhomP (n : ℕ+) : LaurentSeries K →+* HahnSeries ℚ K := lhom K n n.pos

variable {K}

theorem lhom_coeff_expo {N : ℕ} (hN : 0 < N) (a : LaurentSeries K) (k : ℤ) :
    (lhom K N hN a).coeff (expo N k) = a.coeff k :=
  HahnSeries.embDomain_coeff (f := ⟨⟨expo N, expo_inj hN⟩, expo_le hN _ _⟩)

theorem lhom_coeff_off {N : ℕ} (hN : 0 < N) (a : LaurentSeries K) {q : ℚ}
    (hq : ¬ ∃ k : ℤ, expo N k = q) : (lhom K N hN a).coeff q = 0 :=
  HahnSeries.embDomain_of_notMem_range (f := ⟨⟨expo N, expo_inj hN⟩, expo_le hN _ _⟩)
    (fun ⟨k, hk⟩ => hq ⟨k, hk⟩)

theorem lhom_single {N : ℕ} (hN : 0 < N) (k : ℤ) (r : K) :
    lhom K N hN (HahnSeries.single k r) = HahnSeries.single (expo N k) r :=
  HahnSeries.embDomain_single (f := ⟨⟨expo N, expo_inj hN⟩, expo_le hN _ _⟩)

/-- the image of the OWN embedding at index `N` has support in `(1/N)ℤ` -/
theorem pn_lhom {N : ℕ} (hN : 0 < N) (a : LaurentSeries K) : PN N (lhom K N hN a) := by
  intro q hq
  by_contra h
  apply hq
  apply lhom_coeff_off hN a
  rintro ⟨k, rfl⟩
  exact h ⟨k, expo_eq_div N k⟩

/-- OWN preimage construction: a Hahn series with support in `(1/N)ℤ` is in the image of `lhom`. -/
theorem lhom_pre {N : ℕ} (hN : 0 < N) {x : HahnSeries ℚ K} (hx : PN N x) :
    ∃ a : LaurentSeries K, lhom K N hN a = x := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hbdd : BddBelow {k : ℤ | x.coeff (expo N k) ≠ 0} := by
    refine ⟨⌈x.order * N⌉, fun k hk => ?_⟩
    have h1 : x.order ≤ expo N k := HahnSeries.order_le_of_coeff_ne_zero hk
    rw [expo_apply] at h1
    have h2 : x.order * N ≤ k := by
      have h3 := mul_le_mul_of_nonneg_right h1 hNq.le
      rwa [mul_assoc, inv_mul_cancel₀ hNq.ne', mul_one] at h3
    exact Int.ceil_le.2 h2
  refine ⟨⟨fun k => x.coeff (expo N k), hbdd.isWF.isPWO⟩, ?_⟩
  ext q
  by_cases hq : ∃ k : ℤ, expo N k = q
  · obtain ⟨k, rfl⟩ := hq
    rw [lhom_coeff_expo]
  · rw [lhom_coeff_off hN _ hq]
    by_contra h
    obtain ⟨k, hk⟩ := hx q (Ne.symm h)
    exact hq ⟨k, by rw [expo_eq_div, hk]⟩

/-! ### the OWN Puiseux subfield (textbook bounded-denominator definition) -/

variable (K)

/-- OWN Puiseux subfield of `HahnSeries ℚ K`: Hahn series whose support lies in `(1/N)ℤ` for one `N`. -/
noncomputable def PSub : Subfield (HahnSeries ℚ K) where
  carrier := {x | ∃ N : ℕ, 0 < N ∧ PN N x}
  zero_mem' := ⟨1, one_pos, PN.zero 1⟩
  one_mem' := ⟨1, one_pos, PN.one 1⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨N, hN, hx⟩ := hx
    obtain ⟨M, hM, hy⟩ := hy
    refine ⟨N * M, Nat.mul_pos hN hM, (hx.mono M hM).add ?_⟩
    rw [mul_comm]
    exact hy.mono N hN
  mul_mem' := by
    intro x y hx hy
    obtain ⟨N, hN, hx⟩ := hx
    obtain ⟨M, hM, hy⟩ := hy
    refine ⟨N * M, Nat.mul_pos hN hM, (hx.mono M hM).mul ?_⟩
    rw [mul_comm]
    exact hy.mono N hN
  neg_mem' := by
    intro x hx
    obtain ⟨N, hN, hx⟩ := hx
    exact ⟨N, hN, hx.neg⟩
  inv_mem' := by
    intro x hx
    obtain ⟨N, hN, hx⟩ := hx
    obtain ⟨a, rfl⟩ := lhom_pre hN hx
    exact ⟨N, hN, by rw [← map_inv₀]; exact pn_lhom hN _⟩

/-- OWN Puiseux series type: the carrier of `PSub K`. -/
def OwnPuiseux : Type _ := ↥(PSub K)

noncomputable instance : Field (OwnPuiseux K) := inferInstanceAs (Field ↥(PSub K))

variable {K}

theorem mem_PSub {x : HahnSeries ℚ K} : x ∈ PSub K ↔ ∃ N : ℕ, 0 < N ∧ PN N x := Iff.rfl

/-- **OWN support characterization** (same right-hand side as Cureton's
`PuiseuxSeries.mem_subfield_iff_support`, but for the OWN subfield and with an OWN proof). -/
theorem mem_PSub_iff_support {x : HahnSeries ℚ K} :
    x ∈ PSub K ↔ ∃ n : ℕ+, ∀ q ∈ x.support, ∃ k : ℤ, q = (k : ℚ) / (n : ℚ) := by
  constructor
  · intro hx
    obtain ⟨N, hN, hx⟩ := hx
    exact ⟨⟨N, hN⟩, fun q hq => by obtain ⟨k, hk⟩ := hx q hq; exact ⟨k, by rw [hk]; rfl⟩⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, n.pos, fun q hq => by obtain ⟨k, hk⟩ := hn q hq; exact ⟨k, hk⟩⟩

/-- **OWN range characterization**: `PSub K` is the union of the images of the OWN embeddings. -/
theorem mem_PSub_iff_range {x : HahnSeries ℚ K} :
    x ∈ PSub K ↔ ∃ n : ℕ+, ∃ a : LaurentSeries K, lhomP K n a = x := by
  constructor
  · intro hx
    obtain ⟨N, hN, hx⟩ := hx
    obtain ⟨a, ha⟩ := lhom_pre hN hx
    exact ⟨⟨N, hN⟩, a, ha⟩
  · rintro ⟨n, a, rfl⟩
    exact ⟨n, n.pos, pn_lhom n.pos a⟩

theorem lhomP_mem (n : ℕ+) (a : LaurentSeries K) : lhomP K n a ∈ PSub K :=
  mem_PSub_iff_range.2 ⟨n, a, rfl⟩

/-- OWN `K((t))`-embedding into `OwnPuiseux K` (index 1). -/
noncomputable def ownAlgebraMap : LaurentSeries K →+* ↥(PSub K) :=
  (lhomP K 1).codRestrict (PSub K) (lhomP_mem 1)

/-! ### non-vacuity (G5) and the refutation used by plant PF -/

theorem half_mem : HahnSeries.single (1 / 2 : ℚ) (1 : K) ∈ PSub K :=
  ⟨2, by norm_num, PN.single' ⟨1, by norm_num⟩ 1⟩

theorem half_not_range (a : LaurentSeries K) :
    lhom K 1 one_pos a ≠ HahnSeries.single (1 / 2 : ℚ) (1 : K) := by
  intro ha
  obtain ⟨k, hk⟩ := pn_lhom one_pos a (1 / 2)
    (by rw [ha, HahnSeries.coeff_single_same]; exact one_ne_zero)
  rw [Nat.cast_one, div_one] at hk
  have h2 : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- the OWN embeddings at indices 2 and 1 differ (used to refute plant PF's false agreement) -/
theorem lhom_two_ne_one : lhom K 2 (by norm_num) ≠ lhom K 1 one_pos := by
  intro h
  have h1 := congrArg (fun f : LaurentSeries K →+* HahnSeries ℚ K =>
    (f (HahnSeries.single (1 : ℤ) (1 : K))).coeff (1 / 2 : ℚ)) h
  simp only [lhom_single, expo_apply] at h1
  have e1 : ((1 : ℤ) : ℚ) * ((2 : ℕ) : ℚ)⁻¹ = 1 / 2 := by norm_num
  have e2 : ((1 : ℤ) : ℚ) * ((1 : ℕ) : ℚ)⁻¹ = 1 := by norm_num
  rw [e1, e2, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne (by norm_num : (1 / 2 : ℚ) ≠ 1)] at h1
  exact one_ne_zero h1

/-! ### OWN root existence and algebraic closedness over the OWN definitions -/

/-- **OWN root existence with the sharp ramification bound**: a monic `p` of degree `≥ 1` over
`K((t))`, mapped by the OWN embedding at index `N`, has a root with support in `(1/(N k))ℤ`,
`1 ≤ k ≤ deg p`; in particular a root in the OWN subfield. -/
theorem own_exists_root_ram [IsAlgClosed K] [CharZero K] {N : ℕ} (hN : 0 < N)
    {p : Polynomial (LaurentSeries K)} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x : HahnSeries ℚ K, (p.map (lhom K N hN)).eval x = 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.natDegree ∧ PN (N * k) x := by
  have hm := hp.map (lhom K N hN)
  have hd : (p.map (lhom K N hN)).natDegree = p.natDegree := hp.natDegree_map _
  obtain ⟨z, hz, k, hk1, hkd, hzP⟩ := ramBoundN N hN _ hm (by rw [hd]; exact hdeg)
    (fun i => by rw [coeff_map]; exact pn_lhom hN _)
  exact ⟨z, hz, k, hk1, by rw [← hd]; exact hkd, hzP⟩

/-- **OWN root in the OWN Puiseux subfield** (the OWN counterpart of Cureton's
`PuiseuxSeries.exists_root_mem_subfield`, over OUR definitions). -/
theorem own_exists_root_mem_subfield [IsAlgClosed K] [CharZero K] (n : ℕ+)
    {p : Polynomial (LaurentSeries K)} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x ∈ PSub K, (p.map (lhomP K n)).eval x = 0 := by
  obtain ⟨z, hz, k, hk1, -, hzP⟩ := own_exists_root_ram n.pos hp hdeg
  exact ⟨z, ⟨n * k, Nat.mul_pos n.pos hk1, hzP⟩, hz⟩

/-- `RamBoundN K` (OWN, W32) implies that the OWN Puiseux field is algebraically closed. -/
theorem isAlgClosed_own_of_ramBoundN (h : RamBoundN K) : IsAlgClosed (OwnPuiseux K) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  let ι : OwnPuiseux K →+* HahnSeries ℚ K := (PSub K).subtype
  have hιinj : Function.Injective ι := Subtype.val_injective
  have hmem : ∀ y : OwnPuiseux K, ∃ M : ℕ, 0 < M ∧ PN M (ι y) := fun y => y.2
  let Mi : ℕ → ℕ := fun i => Classical.choose (hmem (p.coeff i))
  have hMi : ∀ i, 0 < Mi i ∧ PN (Mi i) (ι (p.coeff i)) := fun i =>
    Classical.choose_spec (hmem (p.coeff i))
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
  let y : OwnPuiseux K := ⟨z, ⟨N * n, Nat.mul_pos hNpos hn1, hzP⟩⟩
  have hy : ι y = z := rfl
  refine ⟨y, hιinj ?_⟩
  rw [map_zero, ← hz, eval_map, ← hy, eval₂_hom]

/-- **OWN algebraic closedness of the OWN Puiseux field**. -/
theorem isAlgClosed_ownPuiseux [IsAlgClosed K] [CharZero K] : IsAlgClosed (OwnPuiseux K) :=
  isAlgClosed_own_of_ramBoundN ramBoundN

end W33P43b.Own
