/-
W35-P43 — (2c) for witnesses: the gap structure of `dh R` at l = 1 and the bound `s·ρ ≤ ν₁`
([GGV2] Remark "gap" TeX l.700 at l = 1: gap(ρ,1) = ρ; proof of Prop "finitas direcciones" l.787–795).
FRESH CODE.
-/
import W35P43.Dehom

set_option autoImplicit false

namespace W35P43
open W32P43 W34P43

section
variable {K : Type*} [Field K]

/-- homogeneous `P`, `ρ ≠ 0`: the coefficient of `z^{m₁}` in `dh P` is the coefficient of `m`. -/
theorem coeff_dh_hom {ρ σ d : ℤ} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 2) K} (hP : HomD K ρ σ d P)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : (dh P).coeff (m 1) = P.coeff m := by
  rw [coeff_dh, Finset.sum_eq_single m]
  · intro m' hm' hne
    rw [Finset.mem_filter] at hm'
    exfalso
    apply hne
    have e1 := hP m' hm'.1
    have e2 := hP m hm
    have hb : (m' 1 : ℤ) = m 1 := by exact_mod_cast hm'.2
    rw [hb] at e1
    have ha : (m' 0 : ℤ) = m 0 := mul_left_cancel₀ hρ (by linarith)
    ext j
    fin_cases j
    · exact_mod_cast ha
    · exact_mod_cast hb
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨hm, rfl⟩)).elim

theorem coeff_dh_eq_zero {P : MvPolynomial (Fin 2) K} {b : ℕ} (h : ∀ m ∈ P.support, m 1 ≠ b) :
    (dh P).coeff b = 0 := by
  rw [coeff_dh]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_filter] at hm
  exact absurd hm.2 (h m hm.1)

theorem exists_of_coeff_dh_ne {P : MvPolynomial (Fin 2) K} {b : ℕ} (h : (dh P).coeff b ≠ 0) :
    ∃ m ∈ P.support, m 1 = b := by
  by_contra hc
  push_neg at hc
  exact h (coeff_dh_eq_zero hc)

/-- **gap structure at l = 1** (kernel, any field): for `R` (k,σ)-homogeneous, `gcd(k,σ) = 1`,
with minimal y-exponent `ν` on its support, `dh R = z^ν · q(z^k)`. -/
theorem gap_structure {k : ℕ} {σ d : ℤ} (hk : 0 < k) (hg : Int.gcd (k : ℤ) σ = 1)
    {P : MvPolynomial (Fin 2) K} (hP : HomD K k σ d P) {ν : ℕ} (hmin : ∀ m ∈ P.support, ν ≤ m 1)
    (hν : ∃ m ∈ P.support, m 1 = ν) :
    ∃ q : Polynomial K, dh P = Polynomial.X ^ ν * Polynomial.expand K k q := by
  obtain ⟨m0, hm0, hm0ν⟩ := hν
  have hidx : ∀ b, (dh P).coeff b ≠ 0 → ν ≤ b ∧ k ∣ b - ν := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := exists_of_coeff_dh_ne hb
    refine ⟨hmin m hm, ?_⟩
    have e1 := hP m hm
    have e2 := hP m0 hm0
    have hd : (k : ℤ) ∣ σ * ((m 1 : ℤ) - m0 1) :=
      ⟨(m0 0 : ℤ) - m 0, by linear_combination e1 - e2⟩
    have hdv := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have hle' : m0 1 ≤ m 1 := by rw [hm0ν]; exact hmin m hm
    rw [← hm0ν]
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hle']
    exact hdv
  have hX : Polynomial.X ^ ν ∣ dh P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro b hb
    by_contra hne
    have := (hidx b hne).1
    omega
  obtain ⟨f, hf⟩ := hX
  refine ⟨Polynomial.contract k f, ?_⟩
  rw [hf]
  congr 1
  ext n
  rw [Polynomial.coeff_expand hk]
  split_ifs with h
  · rw [Polynomial.coeff_contract hk.ne', Nat.div_mul_cancel h]
  · by_contra hn
    have h2 : (dh P).coeff (n + ν) ≠ 0 := by
      rw [hf, Polynomial.coeff_X_pow_mul]
      intro h0
      apply hn
      first | exact h0 | exact h0.symm
    have := (hidx _ h2).2
    rw [Nat.add_sub_cancel] at this
    exact h this

/-- **(2c) for witnesses** (kernel, char 0): `R` (k,σ)-homogeneous, `k > 0`, `gcd(k,σ) = 1`,
`R ≠ 0` with start/end points `st`, `en` (minimal / maximal y-exponent); at every `λ ≠ 0`,
`s·k ≤ ν₁ = en₂ − st₂`, where `s = mult_λ(dh R)`; i.e. `s ≤ N₁ = ν₁/gap(k,1)` (paper l.795). -/
theorem finStep_2c [CharZero K] {k : ℕ} {σ d : ℤ} (hk : 0 < k) (hg : Int.gcd (k : ℤ) σ = 1)
    {R : MvPolynomial (Fin 2) K} (hR : HomD K k σ d R) (hR0 : R ≠ 0) {st en : ℤ × ℤ}
    (hse : StEn K R st en) (l : K) (hl : l ≠ 0) :
    (((dh R).rootMultiplicity l : ℕ) : ℤ) * k ≤ en.2 - st.2 := by
  obtain ⟨⟨ms, hms, hmse⟩, ⟨me, hme, hmee⟩, hall⟩ := hse
  have hst2 : st.2 = (ms 1 : ℤ) := by rw [← hmse]
  have hen2 : en.2 = (me 1 : ℤ) := by rw [← hmee]
  have hmin : ∀ m ∈ R.support, ms 1 ≤ m 1 := by
    intro m hm
    have := (hall m hm).1
    rw [hst2] at this
    exact_mod_cast this
  have hmax : ∀ m ∈ R.support, m 1 ≤ me 1 := by
    intro m hm
    have := (hall m hm).2
    rw [hen2] at this
    exact_mod_cast this
  obtain ⟨q, hq⟩ := gap_structure hk hg hR hmin ⟨ms, hms, rfl⟩
  have hk0 : ((k : ℤ)) ≠ 0 := by exact_mod_cast hk.ne'
  have hdh0 : dh R ≠ 0 := dh_ne_zero hk0 hR hR0
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hq
    exact hdh0 hq
  have hXne : (Polynomial.X ^ ms 1 : Polynomial K) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hEne : Polynomial.expand K k q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hdh0 hq
  have hmul : (dh R).rootMultiplicity l = (Polynomial.expand K k q).rootMultiplicity l := by
    rw [hq, Polynomial.rootMultiplicity_mul (mul_ne_zero hXne hEne),
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hl]), zero_add]
  have hb := gap_bound k hk q hq0 l hl
  rw [← hmul] at hb
  have hb2 : (dh R).rootMultiplicity l * k ≤ (Polynomial.expand K k q).natDegree :=
    (Nat.le_div_iff_mul_le hk).mp hb
  have hdeg : (dh R).natDegree = ms 1 + (Polynomial.expand K k q).natDegree := by
    rw [hq, Polynomial.natDegree_mul hXne hEne, Polynomial.natDegree_X_pow]
  have hle : (dh R).natDegree ≤ me 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    apply coeff_dh_eq_zero
    intro m hm hmN
    have := hmax m hm
    omega
  rw [hst2, hen2]
  have : (dh R).rootMultiplicity l * k + ms 1 ≤ me 1 := by omega
  have h' : (((dh R).rootMultiplicity l * k + ms 1 : ℕ) : ℤ) ≤ (me 1 : ℤ) := by exact_mod_cast this
  push_cast at h'
  linarith

end

end W35P43
