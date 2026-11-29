/-
W35-P43c — [GGV1] (arXiv:1401.1784v3) Theorem "central" (`\label{central}`, TeX l.826–853, = Thm 2.6),
POLYNOMIAL CASE: the encoding differences D3–D6 of `W34P43.Central26`, items (2), (3), (4) derived
in the kernel from the main equation, the endnote computation, and the edge-case test at ρ = 0.
FRESH CODE.
* items (2)/(3)/(4) from `[F, ℓP] = ℓP` (F of degree ρ+σ), `ρ ≠ 0`, char 0, via `dh` (x ↦ 1) and the
  coefficient lemmas `W35P43c.low_main` / `high_main` (a short route: no Prop "extremosnoalineados").
* `edge_rho0`: at (ρ,σ) = (0,1) the W34 encoding of item (4) does NOT follow from the main equation:
  R = y(1+x)², F = xy(1+x), [F,R] = R, and (1,1) is a StEn start point of R (kernel).
* `central_eq_of_div`: the endnote of Thm "central": from `A = [ℓG₀, ℓP] ≠ 0`, `[A, ℓP] = 0` and
  `A·F = ℓG₀·ℓP` follows `[F, ℓP] = ℓP` (kernel, any field).
-/
import W35P43c.Poly
import W35P43.Edge
import W34P43.Central

set_option autoImplicit false

namespace W35P43c
open MvPolynomial W32P43 W34P43 W35P43

section
variable {K : Type*} [Field K]

/-! ## D5: the bracket -/

/-- D5: `W32P43.Jac` is the paper's bracket `[P,Q] := ∂ₓP ∂ᵧQ − ∂ᵧP ∂ₓQ` ([GGV1] l.175), verbatim. -/
theorem jac_paper (P Q : MvPolynomial (Fin 2) K) :
    Jac K P Q = pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q := rfl

/-- D5: normalisation `[x, y] = 1`. -/
theorem jac_XY : Jac K (X 0) (X 1) = 1 := by simp [Jac, pderiv_X]

/-- Leibniz rule in the first slot. -/
theorem jac_mul_left (A B D : MvPolynomial (Fin 2) K) :
    Jac K (A * B) D = A * Jac K B D + B * Jac K A D := by
  unfold Jac
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem jac_self (D : MvPolynomial (Fin 2) K) : Jac K D D = 0 := by unfold Jac; ring

/-! ## D6 and D4: `vW`, `lead`, homogeneity -/

/-- D6: under `0 < v(P)` the convention `vW 0 = 0` never applies (`P ≠ 0`). -/
theorem ne_zero_of_vW_pos {ρ σ : ℤ} {P : MvPolynomial (Fin 2) K} (h : 0 < vW ρ σ P) : P ≠ 0 := by
  intro hP
  subst hP
  simp [vW] at h

/-- `vW` of a nonzero homogeneous polynomial is its degree. -/
theorem vW_of_homD {ρ σ d : ℤ} {F : MvPolynomial (Fin 2) K} (hF0 : F ≠ 0) (hF : HomD K ρ σ d F) :
    vW ρ σ F = d := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hF0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  have hne : F.support.Nonempty := ⟨m, hm'⟩
  unfold vW
  rw [dif_pos hne]
  apply le_antisymm
  · exact Finset.sup'_le hne _ (fun m' h => (hF m' h).le)
  · rw [← hF m hm']
    exact Finset.le_sup' (fun m : Fin 2 →₀ ℕ => ρ * (m 0 : ℤ) + σ * (m 1 : ℤ)) hm'

/-- D4: for `F ≠ 0`, `HomD K ρ σ d F` ⟺ (`F` is (ρ,σ)-homogeneous ∧ `v_{ρ,σ}(F) = d`). -/
theorem homD_iff_hom_vW {ρ σ d : ℤ} {F : MvPolynomial (Fin 2) K} (hF0 : F ≠ 0) :
    HomD K ρ σ d F ↔ (∃ d', HomD K ρ σ d' F) ∧ vW ρ σ F = d :=
  ⟨fun h => ⟨⟨d, h⟩, vW_of_homD hF0 h⟩, fun ⟨⟨d', h⟩, hv⟩ => by
    rw [← hv, vW_of_homD hF0 h]; exact h⟩

theorem lead_coeff_of_mem {ρ σ : ℤ} {P : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (h : m ∈ P.support.filter (fun m => ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) = vW ρ σ P)) :
    (lead ρ σ P).coeff m = P.coeff m := by
  unfold lead
  rw [coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, if_pos rfl]
  · intro b _ hne
    rw [coeff_monomial, if_neg hne]
  · intro hn
    exact absurd h hn

theorem mem_filter_of_lead {ρ σ : ℤ} {P : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (h : (lead ρ σ P).coeff m ≠ 0) :
    m ∈ P.support.filter (fun m => ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) = vW ρ σ P) := by
  by_contra hn
  apply h
  unfold lead
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro m' hm'
  rw [coeff_monomial, if_neg]
  intro heq
  subst heq
  exact hn hm'

/-- `ℓ_{ρ,σ}(P)` is homogeneous of degree `v_{ρ,σ}(P)`. -/
theorem lead_homD (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : HomD K ρ σ (vW ρ σ P) (lead ρ σ P) :=
  fun m hm => (Finset.mem_filter.mp (mem_filter_of_lead (mem_support_iff.mp hm))).2

/-- `ℓ_{ρ,σ}(P) ≠ 0` for `P ≠ 0`. -/
theorem lead_ne_zero (ρ σ : ℤ) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) : lead ρ σ P ≠ 0 := by
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp hP
  have hne : P.support.Nonempty := ⟨m0, mem_support_iff.mpr hm0⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun m : Fin 2 →₀ ℕ => ρ * (m 0 : ℤ) + σ * (m 1 : ℤ))
  have hv : vW ρ σ P = ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) := by
    unfold vW
    rw [dif_pos hne, hmax]
  intro h0
  have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff m) h0
  rw [lead_coeff_of_mem (Finset.mem_filter.mpr ⟨hm, hv.symm⟩)] at this
  simp at this
  exact (mem_support_iff.mp hm) this

/-! ## D3: the StEn encoding -/

/-- D3 (well-definedness for ρ ≠ 0): the StEn points of a homogeneous polynomial are unique. -/
theorem stEn_unique {ρ σ d : ℤ} (hρ : ρ ≠ 0) {R : MvPolynomial (Fin 2) K} (hR : HomD K ρ σ d R)
    {st en st' en' : ℤ × ℤ} (h1 : StEn K R st en) (h2 : StEn K R st' en') :
    st = st' ∧ en = en' := by
  obtain ⟨⟨m1, hm1, e1⟩, ⟨n1, hn1, f1⟩, b1⟩ := h1
  obtain ⟨⟨m2, hm2, e2⟩, ⟨n2, hn2, f2⟩, b2⟩ := h2
  subst e1 e2 f1 f2
  have y1 := (b1 m2 hm2).1
  have y2 := (b2 m1 hm1).1
  have z1 := (b1 n2 hn2).2
  have z2 := (b2 n1 hn1).2
  dsimp only at y1 y2 z1 z2
  have hy : (m1 1 : ℤ) = m2 1 := le_antisymm y1 y2
  have hy' : (n1 1 : ℤ) = n2 1 := le_antisymm z2 z1
  have a1 := hR m1 hm1
  have a2 := hR m2 hm2
  have c1 := hR n1 hn1
  have c2 := hR n2 hn2
  rw [hy] at a1
  rw [hy'] at c1
  have hx : (m1 0 : ℤ) = m2 0 := mul_left_cancel₀ hρ (by linarith)
  have hx' : (n1 0 : ℤ) = n2 0 := mul_left_cancel₀ hρ (by linarith)
  exact ⟨Prod.ext_iff.mpr ⟨hx, hy⟩, Prod.ext_iff.mpr ⟨hx', hy'⟩⟩

/-- existence of the StEn points for `R ≠ 0` (any weights). -/
theorem stEn_exists {R : MvPolynomial (Fin 2) K} (hR0 : R ≠ 0) : ∃ st en, StEn K R st en := by
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp hR0
  have hne : R.support.Nonempty := ⟨m0, mem_support_iff.mpr hm0⟩
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image R.support (fun m : Fin 2 →₀ ℕ => m 1) hne
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image R.support (fun m : Fin 2 →₀ ℕ => m 1) hne
  refine ⟨((a 0 : ℤ), (a 1 : ℤ)), ((b 0 : ℤ), (b 1 : ℤ)), ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
  intro m hm
  refine ⟨?_, ?_⟩
  · show ((a 1 : ℕ) : ℤ) ≤ m 1
    exact_mod_cast hamin m hm
  · show ((m 1 : ℕ) : ℤ) ≤ b 1
    exact_mod_cast hbmax m hm

/-- the bottom StEn point read through `dh`. -/
theorem low_facts {ρ σ u : ℤ} (hρ : ρ ≠ 0) {R : MvPolynomial (Fin 2) K} (hR : HomD K ρ σ u R)
    {st en : ℤ × ℤ} (h : StEn K R st en) :
    ∃ m ∈ R.support, ((m 0 : ℤ), (m 1 : ℤ)) = st ∧ (dh R).coeff (m 1) ≠ 0 ∧
      ∀ k < m 1, (dh R).coeff k = 0 := by
  obtain ⟨⟨m, hm, hmst⟩, -, hb⟩ := h
  refine ⟨m, hm, hmst, ?_, ?_⟩
  · rw [coeff_dh_hom hρ hR hm]
    exact mem_support_iff.mp hm
  · intro k hk
    apply coeff_dh_eq_zero
    intro m' hm' heq
    have := (hb m' hm').1
    rw [← hmst] at this
    dsimp only at this
    omega

/-- the top StEn point read through `dh`. -/
theorem high_facts {ρ σ u : ℤ} (hρ : ρ ≠ 0) {R : MvPolynomial (Fin 2) K} (hR : HomD K ρ σ u R)
    {st en : ℤ × ℤ} (h : StEn K R st en) :
    ∃ m ∈ R.support, ((m 0 : ℤ), (m 1 : ℤ)) = en ∧ (dh R).coeff (m 1) ≠ 0 ∧
      ∀ k, m 1 < k → (dh R).coeff k = 0 := by
  obtain ⟨-, ⟨m, hm, hmen⟩, hb⟩ := h
  refine ⟨m, hm, hmen, ?_, ?_⟩
  · rw [coeff_dh_hom hρ hR hm]
    exact mem_support_iff.mp hm
  · intro k hk
    apply coeff_dh_eq_zero
    intro m' hm' heq
    have := (hb m' hm').2
    rw [← hmen] at this
    dsimp only at this
    omega

end

/-! ## Items (2), (3), (4) from the main equation -/

section Items
variable {K : Type*} [Field K] [CharZero K]

/-- the dehomogenised main equation. -/
theorem main_dh {ρ σ u : ℤ} {R F : MvPolynomial (Fin 2) K} (hR : HomD K ρ σ u R)
    (hF : HomD K ρ σ (ρ + σ) F) (hJ : Jac K F R = R) :
    Polynomial.C ((ρ + σ : ℤ) : K) * dh F * Polynomial.derivative (dh R) -
      Polynomial.C (u : K) * dh R * Polynomial.derivative (dh F) = Polynomial.C (ρ : K) * dh R := by
  have := dehom_heq hR hF 1 (by rw [pow_one]; exact hJ)
  rwa [pow_one] at this

/-- **item (4) from the main equation** (kernel).  Char 0, `ρ ≠ 0`, `R ≠ 0` homogeneous of degree
`u ≠ 0`, `F ≠ 0` homogeneous of degree `ρ+σ`, `[F, R] = R`.  Then no StEn point of `R` is on the
diagonal: `st(R) ≁ (1,1) ≁ en(R)` in the W34 encoding. -/
theorem item4_of_mainEq {ρ σ u : ℤ} (hρ : ρ ≠ 0) (hu : u ≠ 0) {R F : MvPolynomial (Fin 2) K}
    (hR : HomD K ρ σ u R) (hF : HomD K ρ σ (ρ + σ) F) (hF0 : F ≠ 0)
    (hJ : Jac K F R = R) : ∀ st en : ℤ × ℤ, StEn K R st en → st.1 ≠ st.2 ∧ en.1 ≠ en.2 := by
  intro st en hse
  have hid := main_dh hR hF hJ
  have hc : (ρ : K) ≠ 0 := by exact_mod_cast hρ
  have hb : (u : K) ≠ 0 := by exact_mod_cast hu
  have hf0 : dh F ≠ 0 := dh_ne_zero hρ hF hF0
  constructor
  · intro hdiag
    obtain ⟨m, hm, hmst, hps, hpl⟩ := low_facts hρ hR hse
    have e0 : (m 0 : ℤ) = m 1 := by
      have h1 : (m 0 : ℤ) = st.1 := by rw [← hmst]
      have h2 : (m 1 : ℤ) = st.2 := by rw [← hmst]
      rw [h1, h2, hdiag]
    have eu : (ρ + σ) * (m 1 : ℤ) = u := by rw [← hR m hm, e0]; ring
    have hab : ((ρ + σ : ℤ) : K) * ((m 1 : ℕ) : K) = (u : K) := by
      have hc' := congrArg (fun z : ℤ => (z : K)) eu
      push_cast at hc' ⊢
      linear_combination hc'
    exact low_diag hc hb hid hps hpl
      (show (dh F).coeff (dh F).natTrailingDegree ≠ 0 from
        mt Polynomial.trailingCoeff_eq_zero.mp hf0)
      (fun k hk => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk) hab
  · intro hdiag
    obtain ⟨m, hm, hmen, hpn, hph⟩ := high_facts hρ hR hse
    have e0 : (m 0 : ℤ) = m 1 := by
      have h1 : (m 0 : ℤ) = en.1 := by rw [← hmen]
      have h2 : (m 1 : ℤ) = en.2 := by rw [← hmen]
      rw [h1, h2, hdiag]
    have eu : (ρ + σ) * (m 1 : ℤ) = u := by rw [← hR m hm, e0]; ring
    have hab : ((ρ + σ : ℤ) : K) * ((m 1 : ℕ) : K) = (u : K) := by
      have hc' := congrArg (fun z : ℤ => (z : K)) eu
      push_cast at hc' ⊢
      linear_combination hc'
    exact high_diag hc hb hid hpn hph
      (show (dh F).coeff (dh F).natDegree ≠ 0 from
        mt Polynomial.leadingCoeff_eq_zero.mp hf0)
      (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk) hab

/-- **item (2) from the main equation** (kernel): `st(R) ∼ st(F)` (cross product 0) or
`st(F) = (1,1)`. -/
theorem item2_of_mainEq {ρ σ u : ℤ} (hρ : ρ ≠ 0) {R F : MvPolynomial (Fin 2) K}
    (hR : HomD K ρ σ u R) (hF : HomD K ρ σ (ρ + σ) F) (hJ : Jac K F R = R)
    {st en stF enF : ℤ × ℤ} (hse : StEn K R st en) (hseF : StEn K F stF enF) :
    st.1 * stF.2 - st.2 * stF.1 = 0 ∨ stF = (1, 1) := by
  have hid := main_dh hR hF hJ
  have hc : (ρ : K) ≠ 0 := by exact_mod_cast hρ
  obtain ⟨m, hm, hmst, hps, hpl⟩ := low_facts hρ hR hse
  obtain ⟨mF, hmF, hmFst, hft, hfl⟩ := low_facts hρ hF hseF
  subst hmst hmFst
  dsimp only
  have eR := hR m hm
  have eF := hF mF hmF
  rcases low_main hc hid hps hpl hft hfl with ⟨ht, -⟩ | ⟨ht, has⟩
  · right
    have ht' : (mF 1 : ℤ) = 1 := by exact_mod_cast ht
    rw [ht'] at eF
    have hx : (mF 0 : ℤ) = 1 := mul_left_cancel₀ hρ (by linarith)
    rw [hx, ht']
  · left
    have ht' : (mF 1 : ℤ) = 0 := by exact_mod_cast ht
    have hZ : (((ρ + σ) * (m 1 : ℤ) : ℤ) : K) = 0 := by
      push_cast; push_cast at has; linear_combination has
    have hZ' : (ρ + σ) * (m 1 : ℤ) = 0 := Int.cast_eq_zero.mp hZ
    rw [ht'] at eF ⊢
    have key : ρ * ((m 1 : ℤ) * (mF 0 : ℤ)) = 0 := by
      have : ρ * (mF 0 : ℤ) = ρ + σ := by linarith
      calc ρ * ((m 1 : ℤ) * (mF 0 : ℤ)) = (ρ * (mF 0 : ℤ)) * (m 1 : ℤ) := by ring
        _ = (ρ + σ) * (m 1 : ℤ) := by rw [this]
        _ = 0 := hZ'
    have := (mul_eq_zero.mp key).resolve_left hρ
    linear_combination -this

/-- **item (3) from the main equation** (kernel): `en(R) ∼ en(F)` or `en(F) = (1,1)`. -/
theorem item3_of_mainEq {ρ σ u : ℤ} (hρ : ρ ≠ 0) {R F : MvPolynomial (Fin 2) K}
    (hR : HomD K ρ σ u R) (hF : HomD K ρ σ (ρ + σ) F) (hJ : Jac K F R = R)
    {st en stF enF : ℤ × ℤ} (hse : StEn K R st en) (hseF : StEn K F stF enF) :
    en.1 * enF.2 - en.2 * enF.1 = 0 ∨ enF = (1, 1) := by
  have hid := main_dh hR hF hJ
  have hc : (ρ : K) ≠ 0 := by exact_mod_cast hρ
  obtain ⟨m, hm, hmen, hpn, hph⟩ := high_facts hρ hR hse
  obtain ⟨mF, hmF, hmFen, hft, hfh⟩ := high_facts hρ hF hseF
  subst hmen hmFen
  dsimp only
  have eR := hR m hm
  have eF := hF mF hmF
  rcases high_main hc hid hpn hph hft hfh with ⟨ht, -⟩ | ⟨-, has⟩
  · right
    have ht' : (mF 1 : ℤ) = 1 := by exact_mod_cast ht
    rw [ht'] at eF
    have hx : (mF 0 : ℤ) = 1 := mul_left_cancel₀ hρ (by linarith)
    rw [hx, ht']
  · left
    have hZ : (((ρ + σ) * (m 1 : ℤ) - u * (mF 1 : ℤ) : ℤ) : K) = 0 := by
      push_cast; push_cast at has; linear_combination has
    have hZ' : (ρ + σ) * (m 1 : ℤ) - u * (mF 1 : ℤ) = 0 := Int.cast_eq_zero.mp hZ
    -- ρ · cross = u t − (ρ+σ) s
    have key : ρ * ((m 0 : ℤ) * (mF 1 : ℤ) - (m 1 : ℤ) * (mF 0 : ℤ)) = 0 := by
      have e1 : ρ * (m 0 : ℤ) = u - σ * (m 1 : ℤ) := by linarith
      have e2 : ρ * (mF 0 : ℤ) = ρ + σ - σ * (mF 1 : ℤ) := by linarith
      calc ρ * ((m 0 : ℤ) * (mF 1 : ℤ) - (m 1 : ℤ) * (mF 0 : ℤ))
          = (ρ * (m 0 : ℤ)) * (mF 1 : ℤ) - (ρ * (mF 0 : ℤ)) * (m 1 : ℤ) := by ring
        _ = (u - σ * (m 1 : ℤ)) * (mF 1 : ℤ) - (ρ + σ - σ * (mF 1 : ℤ)) * (m 1 : ℤ) := by
          rw [e1, e2]
        _ = -((ρ + σ) * (m 1 : ℤ) - u * (mF 1 : ℤ)) := by ring
        _ = 0 := by rw [neg_eq_zero]; exact hZ'
    exact (mul_eq_zero.mp key).resolve_left hρ

end Items

/-! ## The endnote computation and the reduced statement -/

section Reduce
variable {K : Type*} [Field K]

/-- **endnote of Thm "central"** (kernel, any field): `A = [B, Pl] ≠ 0`, `[A, Pl] = 0` and
`A·F = B·Pl` give `[F, Pl] = Pl`. -/
theorem central_eq_of_div {A B Pl F : MvPolynomial (Fin 2) K} (hA : A = Jac K B Pl) (hA0 : A ≠ 0)
    (hAP : Jac K A Pl = 0) (hdiv : A * F = B * Pl) : Jac K F Pl = Pl := by
  have h1 := jac_mul_left A F Pl
  have h2 := jac_mul_left B Pl Pl
  have h3 := jac_self (K := K) Pl
  rw [hdiv] at h1
  exact mul_left_cancel₀ hA0 (by linear_combination -h1 + h2 + B * h3 - F * hAP - Pl * hA)

end Reduce

/-- the main equation of Thm "central" (polynomial case, ρ > 0): the first conjunct of
`W34P43.Central26`, with `0 < ρ` added (D3). NAMED PREDICATE, not assumed anywhere as true. -/
def MainEq (K : Type*) [Field K] : Prop :=
  ∀ (ρ σ : ℤ) (P Q : MvPolynomial (Fin 2) K), Int.gcd ρ σ = 1 → 0 < ρ + σ → 0 < ρ →
    0 < vW ρ σ P → (∃ c : K, c ≠ 0 ∧ Jac K P Q = C c) →
    ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)), G₀ ≠ 0 ∧
      ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ HomD K ρ σ (ρ + σ) F ∧
        Jac K F (lead ρ σ P) = lead ρ σ P ∧
        Jac K (lead ρ σ G₀) (lead ρ σ P) * F = lead ρ σ G₀ * lead ρ σ P

/-- `W34P43.Central26` restricted to `0 < ρ` (the region where the StEn encoding is the paper's
st/en, D3). -/
def Central26pos (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ (ρ σ : ℤ) (P Q : MvPolynomial (Fin 2) K), Int.gcd ρ σ = 1 → 0 < ρ + σ → 0 < ρ →
    0 < vW ρ σ P → (∃ c : K, c ≠ 0 ∧ Jac K P Q = C c) →
    (∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)), G₀ ≠ 0 ∧
      ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ HomD K ρ σ (ρ + σ) F ∧
        Jac K F (lead ρ σ P) = lead ρ σ P ∧
        Jac K (lead ρ σ G₀) (lead ρ σ P) * F = lead ρ σ G₀ * lead ρ σ P) ∧
    (∀ st en : ℤ × ℤ, StEn K (lead ρ σ P) st en → st.1 ≠ st.2 ∧ en.1 ≠ en.2)

/-- **Central26pos from the main equation** (kernel).  CONDITIONAL on `MainEq K`; the first
conjunct is carried verbatim — this is NOT a discharge of Thm 2.6; it discharges item (4). -/
theorem central26pos_of_mainEq {K : Type*} [Field K] [CharZero K] (hM : MainEq K) :
    Central26pos K := by
  intro ρ σ P Q hg hs hρ hv hK
  have hmain := hM ρ σ P Q hg hs hρ hv hK
  refine ⟨hmain, ?_⟩
  obtain ⟨G₀, -, -, F, hF0, hF, hJ, -⟩ := hmain
  exact item4_of_mainEq hρ.ne' hv.ne' (lead_homD ρ σ P) hF hF0 hJ

/-- the Joseph data of the proof of Thm "central" ([GGV1] Lemma "Lema Joseph" l.620 + [J] Lemma 2.2
divisibility + homogeneity of the quotient), as ONE NAMED PREDICATE. -/
def JosephData (K : Type*) [Field K] : Prop :=
  ∀ (ρ σ : ℤ) (P Q : MvPolynomial (Fin 2) K), Int.gcd ρ σ = 1 → 0 < ρ + σ → 0 < ρ →
    0 < vW ρ σ P → (∃ c : K, c ≠ 0 ∧ Jac K P Q = C c) →
    ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)), G₀ ≠ 0 ∧
      Jac K (lead ρ σ G₀) (lead ρ σ P) ≠ 0 ∧
      Jac K (Jac K (lead ρ σ G₀) (lead ρ σ P)) (lead ρ σ P) = 0 ∧
      ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ HomD K ρ σ (ρ + σ) F ∧
        Jac K (lead ρ σ G₀) (lead ρ σ P) * F = lead ρ σ G₀ * lead ρ σ P

/-- **MainEq from the Joseph data** (kernel; CONDITIONAL on `JosephData K`). -/
theorem mainEq_of_joseph {K : Type*} [Field K] (hJ : JosephData K) : MainEq K := by
  intro ρ σ P Q hg hs hρ hv hK
  obtain ⟨G₀, hG, hG0, hA0, hAP, F, hF0, hF, hdiv⟩ := hJ ρ σ P Q hg hs hρ hv hK
  exact ⟨G₀, hG, hG0, F, hF0, hF, central_eq_of_div rfl hA0 hAP hdiv, hdiv⟩

/-! ## Edge-case kernel test at ρ = 0 (F-605) -/

noncomputable def R1 : MvPolynomial (Fin 2) ℚ := mo 0 1 1 + mo 1 1 2 + mo 2 1 1
noncomputable def F1 : MvPolynomial (Fin 2) ℚ := mo 1 1 1 + mo 2 1 1

theorem R1_eq : R1 = X 1 * ((1 + X 0) * (1 + X 0)) := by
  have e4 : C (2 : ℚ) = (2 : MvPolynomial (Fin 2) ℚ) := map_ofNat C 2
  simp only [R1, mo_eq, map_one, e4, pow_zero, pow_one]
  ring

theorem F1_eq : F1 = X 0 * X 1 * (1 + X 0) := by
  simp only [F1, mo_eq, map_one, pow_one]
  ring

theorem jac_F1_R1 : Jac ℚ F1 R1 = R1 := by
  have d00 : pderiv 0 (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by simp [pderiv_X]
  have d01 : pderiv 0 (X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by simp [pderiv_X]
  have d10 : pderiv 1 (X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by simp [pderiv_X]
  have d11 : pderiv 1 (X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by simp [pderiv_X]
  rw [R1_eq, F1_eq]
  simp only [Jac, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, d00, d01, d10, d11,
    smul_eq_mul]
  ring

theorem supp_R1 : ∀ m ∈ R1.support, m = Finsupp.single 0 0 + Finsupp.single 1 1 ∨
    m = Finsupp.single 0 1 + Finsupp.single 1 1 ∨ m = Finsupp.single 0 2 + Finsupp.single 1 1 := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · rcases Finset.mem_union.mp (support_add h) with h | h
    · left; simpa using support_monomial_subset h
    · right; left; simpa using support_monomial_subset h
  · right; right; simpa using support_monomial_subset h

theorem mem_R1 (a : ℕ) (ha : a ≤ 2) : Finsupp.single 0 a + Finsupp.single 1 1 ∈ R1.support := by
  rw [mem_support_iff]
  interval_cases a <;> simp [R1, mo, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]

theorem stEn_R1 (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    StEn ℚ R1 ((a : ℤ), 1) ((b : ℤ), 1) := by
  refine ⟨⟨_, mem_R1 a ha, by simp⟩, ⟨_, mem_R1 b hb, by simp⟩, ?_⟩
  intro m hm
  rcases supp_R1 m hm with rfl | rfl | rfl <;> simp

theorem R1_ne_zero : R1 ≠ 0 := by
  intro h
  have := mem_R1 0 (by norm_num)
  rw [h] at this
  simp at this

theorem F1_ne_zero : F1 ≠ 0 := by
  intro h
  have : (F1).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
    simp [F1, mo, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  rw [h] at this
  simp at this

/-- **edge-case test (F-605) at (ρ,σ) = (0,1)** (kernel).  `R1 = y(1+x)²`, `F1 = xy(1+x)` satisfy
every hypothesis of `item4_of_mainEq` except `ρ ≠ 0` (degree u = 1 ≠ 0), yet `(1,1)` is a StEn start
point of `R1`; and the StEn points are not unique (`(0,1)` is another). So the W34 encoding of item (4)
does not follow from the main equation at ρ = 0, and `ρ ≠ 0` cannot be dropped from
`item4_of_mainEq`. -/
theorem edge_rho0 :
    HomD ℚ 0 1 1 R1 ∧ R1 ≠ 0 ∧ HomD ℚ 0 1 (0 + 1) F1 ∧ F1 ≠ 0 ∧ Jac ℚ F1 R1 = R1 ∧
      StEn ℚ R1 (1, 1) (0, 1) ∧ StEn ℚ R1 (0, 1) (2, 1) := by
  refine ⟨?_, R1_ne_zero, ?_, F1_ne_zero, jac_F1_R1, ?_, ?_⟩
  · exact homD_add (homD_add (homD_mo 0 1 1 (by norm_num)) (homD_mo 1 1 2 (by norm_num)))
      (homD_mo 2 1 1 (by norm_num))
  · exact homD_add (homD_mo 1 1 1 (by norm_num)) (homD_mo 2 1 1 (by norm_num))
  · exact_mod_cast stEn_R1 1 0 (by norm_num) (by norm_num)
  · exact_mod_cast stEn_R1 0 2 (by norm_num) (by norm_num)

/-- quantified form: `item4_of_mainEq` with `ρ ≠ 0` dropped is FALSE (kernel). -/
theorem item4_needs_rho :
    ¬ (∀ (ρ σ u : ℤ) (R F : MvPolynomial (Fin 2) ℚ), u ≠ 0 → HomD ℚ ρ σ u R →
        HomD ℚ ρ σ (ρ + σ) F → F ≠ 0 → Jac ℚ F R = R →
        ∀ st en : ℤ × ℤ, StEn ℚ R st en → st.1 ≠ st.2 ∧ en.1 ≠ en.2) := by
  intro H
  obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := edge_rho0
  exact (H 0 1 1 R1 F1 one_ne_zero h1 h3 h4 h5 (1, 1) (0, 1) h6).1 rfl

end W35P43c
