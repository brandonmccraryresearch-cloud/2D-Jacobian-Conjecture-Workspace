/-
W35-P43 — DISCHARGE of `FinDir312c` (char 0).  FRESH CODE.
* `maxGrado_poly` : [GGV2] Lemma `\label{maximo grado}` (arXiv:1605.09430, TeX l.666), proved at the
  dehomogenised level from eq. `heq` by a leading-coefficient comparison (no use of [GGV1] Prop 2.4):
  `deg g ≤ (i−1)·deg r + 1`.
* `case3_holds : Case3 K` (any char-0 `K`) — the λ = 0 branch (paper l.796ff), proved directly from
  `u t = v s` (the paper's appeal to [GGV1] Prop 2.4(1) is not needed once `u t = v s` is given).
* `root2b_closed : Root2b L` for algebraically closed char-0 `L` — paper l.751–762 (counting linear
  factors with `maxGrado_poly`; case (1) excluded by the gap bound + the "Moreover" clause).
* `finDir312c_holds : FinDir312c K` for every char-0 field `K : Type`, via `AlgebraicClosure K`.
* `plPaper_sub_plabs_uc`, `genCore_abs_of_paper_uc` : the W34 consumers with the premise removed.
-/
import W35P43.Edge

set_option autoImplicit false

namespace W35P43
open W32P43 W33P43 W34P43 Polynomial

section
variable {K : Type} [Field K] [CharZero K]

/-- **[GGV2] Lemma "maximo grado"** (dehomogenised form, kernel, char 0). -/
theorem maxGrado_poly (r g : K[X]) (u v : ℤ) (ρ : K) (j : ℕ)
    (heq : C (v : K) * g * derivative r - C (u : K) * r * derivative g = C ρ * r ^ (j + 1))
    (ha : 1 ≤ r.natDegree) (hg : g ≠ 0) (hr : r ≠ 0) (hu : 0 < u) (hvle : v ≤ (j : ℤ) * u) :
    g.natDegree ≤ j * r.natDegree + 1 := by
  by_contra hb
  push_neg at hb
  have hn1 : g.natDegree + (r.natDegree - 1) = g.natDegree + (derivative r).natDegree := by
    rw [natDegree_derivative]
  have hn2 : g.natDegree + (r.natDegree - 1) = r.natDegree + (derivative g).natDegree := by
    rw [natDegree_derivative]; omega
  have c1 : (C (v : K) * g * derivative r).coeff (g.natDegree + (r.natDegree - 1)) =
      (v : K) * (g.leadingCoeff * (r.leadingCoeff * (r.natDegree : K))) := by
    rw [mul_assoc, coeff_C_mul, hn1, coeff_mul_degree_add_degree, leadingCoeff_derivative]
  have c2 : (C (u : K) * r * derivative g).coeff (g.natDegree + (r.natDegree - 1)) =
      (u : K) * (r.leadingCoeff * (g.leadingCoeff * (g.natDegree : K))) := by
    rw [mul_assoc, coeff_C_mul, hn2, coeff_mul_degree_add_degree, leadingCoeff_derivative]
  have hlt : (j + 1) * r.natDegree < g.natDegree + (r.natDegree - 1) := by
    have e : (j + 1) * r.natDegree = j * r.natDegree + r.natDegree := by ring
    rw [e]
    generalize j * r.natDegree = w at hb ⊢
    omega
  have c3 : (C ρ * r ^ (j + 1)).coeff (g.natDegree + (r.natDegree - 1)) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    calc (C ρ * r ^ (j + 1)).natDegree ≤ (r ^ (j + 1)).natDegree := natDegree_C_mul_le _ _
      _ ≤ (j + 1) * r.natDegree := natDegree_pow_le
      _ < _ := hlt
  have hc := congrArg (fun p => p.coeff (g.natDegree + (r.natDegree - 1))) heq
  simp only [coeff_sub] at hc
  rw [c1, c2, c3] at hc
  have hlg : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hlr : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr
  have hk : (((v * r.natDegree - u * g.natDegree : ℤ)) : K) * (g.leadingCoeff * r.leadingCoeff) = 0 := by
    push_cast
    linear_combination hc
  rcases mul_eq_zero.mp hk with h | h
  · have hz : v * r.natDegree - u * g.natDegree = 0 := by exact_mod_cast h
    have hbZ : (j : ℤ) * r.natDegree + 1 < g.natDegree := by exact_mod_cast hb
    have h1 := mul_le_mul_of_nonneg_right hvle (Nat.cast_nonneg (α := ℤ) r.natDegree)
    have h2 := mul_lt_mul_of_pos_left hbZ hu
    nlinarith
  · exact mul_ne_zero hlg hlr h

/-- multiplicity of `0` in `dh P` is the minimal y-exponent (kernel, any field). -/
theorem mult0_eq_low {ρ σ d : ℤ} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 2) K} (hP : HomD K ρ σ d P)
    {ms : Fin 2 →₀ ℕ} (hms : ms ∈ P.support) (hmin : ∀ m ∈ P.support, ms 1 ≤ m 1) :
    (dh P).rootMultiplicity 0 = ms 1 := by
  have hP0 : P ≠ 0 := fun h => by rw [h] at hms; simp at hms
  have hr0 := dh_ne_zero hρ hP hP0
  have cβ : (dh P).coeff (ms 1) ≠ 0 := by
    rw [coeff_dh_hom hρ hP hms]; exact MvPolynomial.mem_support_iff.mp hms
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    have hd : X ^ (ms 1 + 1) ∣ dh P := by
      have := (le_rootMultiplicity_iff hr0 (a := 0) (n := ms 1 + 1)).mp hc
      simpa using this
    exact cβ (X_pow_dvd_iff.mp hd (ms 1) (Nat.lt_succ_self _))
  · rw [le_rootMultiplicity_iff hr0]
    simp only [map_zero, sub_zero]
    rw [X_pow_dvd_iff]
    intro b hb
    apply coeff_dh_eq_zero
    intro m hm hmb
    have := hmin m hm
    omega

/-- a lowest monomial of `G` with y-exponent `mult_0 (dh G)` (kernel, any field). -/
theorem exists_low_of_mult0 {P : MvPolynomial (Fin 2) K} (hr0 : dh P ≠ 0) :
    ∃ m ∈ P.support, m 1 = (dh P).rootMultiplicity 0 := by
  apply exists_of_coeff_dh_ne
  intro hc
  have h1 : X ^ ((dh P).rootMultiplicity 0) ∣ dh P := by
    have := (le_rootMultiplicity_iff hr0 (a := 0) (n := (dh P).rootMultiplicity 0)).mp le_rfl
    simpa using this
  have h2 : X ^ ((dh P).rootMultiplicity 0 + 1) ∣ dh P := by
    rw [X_pow_dvd_iff]
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
    · exact X_pow_dvd_iff.mp h1 b h
    · rw [h]; exact hc
  have h3 := (le_rootMultiplicity_iff hr0 (a := 0) (n := (dh P).rootMultiplicity 0 + 1)).mpr
    (by simpa using h2)
  omega

/-- **Case (3) of [GGV2] Prop "finitas direcciones" (λ = 0 branch)** (kernel, char 0). -/
theorem case3_holds : Case3 K := by
  intro ρ σ α β α' β' u v R G i hdir hi hR hG hse hne hJ hu h12 hs hut
  obtain ⟨hg1, hρ, hρσ⟩ := hdir
  obtain ⟨⟨ms, hms, hmse⟩, ⟨me, hme, hmee⟩, hall⟩ := hse
  simp only [Prod.mk.injEq] at hmse hmee
  have hR0 : R ≠ 0 := fun h0 => by rw [h0] at hms; simp at hms
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0] at hJ
    have : Jac K 0 R = 0 := by simp [Jac]
    rw [this] at hJ
    exact pow_ne_zero i hR0 hJ.symm
  have hmin : ∀ m ∈ R.support, ms 1 ≤ m 1 := by
    intro m hm
    have := (hall m hm).1
    simp only at this
    omega
  have hsβ := mult0_eq_low hρ.ne' hR hms hmin
  have hg0 := dh_ne_zero hρ.ne' hG hG0
  obtain ⟨mG, hmG, hmGt⟩ := exists_low_of_mult0 hg0
  generalize htd : (dh G).rootMultiplicity 0 = t at hut hmGt
  rw [hsβ] at hut
  have hms' := hR ms hms
  rw [hmse.1, hmse.2] at hms'
  have hmG' := hG mG hmG
  rw [hmGt] at hmG'
  have hv := prop113 hR hG hR0 i hJ
  have hupos : 0 < u := by linarith
  have hutZ : v * (ms 1 : ℤ) - u * (t : ℤ) = 0 := by
    have : ((v * (ms 1 : ℤ) - u * (t : ℤ) : ℤ) : K) = 0 := by push_cast; exact hut
    exact_mod_cast this
  rw [hmse.2] at hutZ
  have hgpos : 0 < Int.gcd u v := Int.gcd_pos_of_ne_zero_left _ hupos.ne'
  obtain ⟨d, u', v', hd, hcop, hu', hv'⟩ := Int.exists_gcd_one' hgpos
  subst hu' hv'
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hu'pos : 0 < u' := by
    by_contra hc; push_neg at hc; nlinarith
  set T : ℤ := u' * ((i : ℤ) - 1) - v' with hT
  have hTd : T * d + (ρ + σ) = 0 := by
    have e : u' * (T * d + (ρ + σ)) = 0 := by rw [hT]; linear_combination (-u') * hv
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h hu'pos.ne'
    · exact h
  have hT0 : 0 < T := by nlinarith
  have hTu : T < u' := by nlinarith
  -- divisibility
  have hdvβ : u' ∣ β := by
    have e : u' * (t : ℤ) = v' * β := by
      have : d * (u' * t - v' * β) = 0 := by linear_combination -hutZ
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hdZ.ne'
      · linarith
    exact Int.dvd_of_dvd_mul_right_of_gcd_one ⟨t, by rw [← e]⟩ hcop
  have hdvα : u' ∣ α := by
    have e : u' * (t : ℤ) = v' * β := by
      have : d * (u' * t - v' * β) = 0 := by linear_combination -hutZ
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hdZ.ne'
      · linarith
    have e2 : ρ * (u' * (mG 0 : ℤ) - v' * α) = 0 := by
      linear_combination u' * hmG' - v' * hms' - σ * e
    have e3 : u' * (mG 0 : ℤ) = v' * α := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h hρ.ne'
      · linarith
    exact Int.dvd_of_dvd_mul_right_of_gcd_one ⟨(mG 0 : ℤ), by rw [← e3]⟩ hcop
  have hgcd : u'.toNat ∣ Int.gcd α β := by
    have e : ((u'.toNat : ℕ) : ℤ) = u' := Int.toNat_of_nonneg hu'pos.le
    exact Int.dvd_gcd (by rw [e]; exact hdvα) (by rw [e]; exact hdvβ)
  refine ⟨u'.toNat, T.toNat, by omega, by omega, ?_, Or.inr hgcd⟩
  rw [Int.toNat_of_nonneg hT0.le, Int.toNat_of_nonneg hu'pos.le]
  have hu2 : (u' * d : ℤ) = ρ * α + σ * β := by linarith
  linear_combination u' * hTd - T * hu2

end

/-- **Root step over an algebraically closed char-0 field** (kernel): `Root2b L`. -/
theorem root2b_closed {L : Type} [Field L] [CharZero L] [IsAlgClosed L] : Root2b L := by
  classical
  intro ρ σ α β α' β' u v R G i hdir hi hR hG hse hne hJ hu h12
  by_contra H
  push_neg at H
  obtain ⟨hg1, hρ, hρσ⟩ := hdir
  have hgeo := stEn_geo hρ ⟨R, G, u, v, i, hi, hR, hG, hse, hne, hJ⟩
  obtain ⟨-, hββ', -, hβ0, -, hβ'0⟩ := hgeo
  have hse0 := hse
  obtain ⟨⟨ms, hms, hmse⟩, ⟨me, hme, hmee⟩, hall⟩ := hse0
  simp only [Prod.mk.injEq] at hmse hmee
  have hR0 : R ≠ 0 := fun h0 => by rw [h0] at hms; simp at hms
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0] at hJ
    have : Jac L 0 R = 0 := by simp [Jac]
    rw [this] at hJ
    exact pow_ne_zero i hR0 hJ.symm
  have hr0 := dh_ne_zero hρ.ne' hR hR0
  have hg0 := dh_ne_zero hρ.ne' hG hG0
  have cβ : (dh R).coeff (ms 1) ≠ 0 := by
    rw [coeff_dh_hom hρ.ne' hR hms]; exact MvPolynomial.mem_support_iff.mp hms
  have cβ' : (dh R).coeff (me 1) ≠ 0 := by
    rw [coeff_dh_hom hρ.ne' hR hme]; exact MvPolynomial.mem_support_iff.mp hme
  have hdeg : me 1 ≤ (dh R).natDegree := le_natDegree_of_ne_zero cβ'
  have hlt : ms 1 < me 1 := by omega
  have hms' := hR ms hms
  rw [hmse.1, hmse.2] at hms'
  have hme' := hR me hme
  rw [hmee.1, hmee.2] at hme'
  have hupos : 0 < u := by linarith
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hv := prop113 hR hG hR0 (j + 1) hJ
  have hvle : v ≤ (j : ℤ) * u := by push_cast at hv; nlinarith
  have hmg := maxGrado_poly (dh R) (dh G) u v (ρ : L) j (dehom_heq hR hG (j + 1) hJ)
    (by omega) hg0 hr0 hupos hvle
  -- every root satisfies the first alternative of eq2
  have hpt : ∀ a ∈ (dh R).roots.toFinset,
      (dh G).rootMultiplicity a = (dh R).rootMultiplicity a * j + 1 := by
    intro a ha
    have hs : 0 < (dh R).rootMultiplicity a := by
      rw [Multiset.mem_toFinset, mem_roots hr0] at ha
      exact (rootMultiplicity_pos hr0).mpr ha
    have hm := (witness_mult hρ.ne' hR hG hR0 hG0 (j + 1) hJ a hs).resolve_left (H a hs)
    rw [mul_add, mul_one] at hm
    omega
  have hsum_s : ∑ a ∈ (dh R).roots.toFinset, (dh R).rootMultiplicity a = (dh R).natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl (fun a _ => (count_roots _).symm)
  have hsum_t : ∑ a ∈ (dh R).roots.toFinset, (dh G).rootMultiplicity a ≤ (dh G).natDegree := by
    calc ∑ a ∈ (dh R).roots.toFinset, (dh G).rootMultiplicity a
        = ∑ a ∈ (dh R).roots.toFinset, (dh G).roots.count a :=
          Finset.sum_congr rfl (fun a _ => (count_roots _).symm)
      _ ≤ ∑ a ∈ (dh R).roots.toFinset ∪ (dh G).roots.toFinset, (dh G).roots.count a :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = ∑ a ∈ (dh G).roots.toFinset, (dh G).roots.count a :=
          (Finset.sum_subset Finset.subset_union_right (fun x _ hx =>
            Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h)))).symm
      _ = Multiset.card (dh G).roots := Multiset.toFinset_sum_count_eq _
      _ ≤ (dh G).natDegree := card_roots' _
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_s,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum_t
  have hcard : ((dh R).roots.toFinset).card ≤ 1 := by
    have e : (dh R).natDegree * j = j * (dh R).natDegree := mul_comm _ _
    rw [e] at hsum_t
    generalize j * (dh R).natDegree = w at hsum_t hmg
    omega
  have hne' : ((dh R).roots.toFinset).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hsum_s
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hcard hne'.card_pos)
  rw [ha, Finset.sum_singleton] at hsum_s
  by_cases ha0 : a = 0
  · subst ha0
    have hd : X ^ (dh R).natDegree ∣ dh R := by
      have := (le_rootMultiplicity_iff hr0 (a := 0) (n := (dh R).natDegree)).mp hsum_s.ge
      simpa using this
    exact cβ (X_pow_dvd_iff.mp hd (ms 1) (by omega))
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ρ := ⟨ρ.toNat, Int.toNat_of_nonneg hρ.le⟩
    subst hk
    have hb := finStep_2c (by exact_mod_cast hρ) hg1 hR hR0 hse a ha0
    rw [hsum_s] at hb
    simp only at hb
    have hk1 : (k : ℤ) ≤ 1 := by
      have hd1 : (1 : ℤ) ≤ (dh R).natDegree := by exact_mod_cast (show 1 ≤ (dh R).natDegree by omega)
      have hd2 : β' ≤ (dh R).natDegree := by rw [← hmee.2]; exact_mod_cast hdeg
      nlinarith
    have hσ : σ + 2 ≤ 0 := by linarith
    nlinarith [mul_nonneg (neg_nonneg.mpr hσ) hβ'0]

/-- **`FinDir312c` DISCHARGED** (kernel): [GGV2] Prop "finitas direcciones" at ℓ = l = 1 in the
W34 encoding holds over every char-0 field `K : Type`. -/
theorem finDir312c_holds (K : Type) [Field K] [CharZero K] : FinDir312c K :=
  finDir312_of_root_ext (algebraMap K (AlgebraicClosure K)) root2b_closed case3_holds

/-- `PLpaper ⊆ PLabs` over char-0 fields, unconditionally (kernel). -/
theorem plPaper_sub_plabs_uc {K : Type} [Field K] [CharZero K] :
    ∀ a b : ℤ, PLpaper K a b → PLabs a b :=
  plPaper_sub_plabs_c (finDir312c_holds K)

/-- `GenCore K (PLpaper K) ⇒ GenCore K PLabs` over char-0 fields, unconditionally (kernel). -/
theorem genCore_abs_of_paper_uc {K : Type} [Field K] [CharZero K]
    (hG : GenCore K (PLpaper K)) : GenCore K PLabs :=
  genCore_abs_of_paper_c (finDir312c_holds K) hG

end W35P43
