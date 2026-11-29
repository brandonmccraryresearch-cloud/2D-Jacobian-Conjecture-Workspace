/-
W35-P43 — FinDir312 ([GGV2] Prop "finitas direcciones", case (2)) from a root: kernel reduction of
the named premise `FinDir312` to the paper's two remaining hand steps.  FRESH CODE.
* `prop113`  : [GGV1] Prop 1.13 consequence `v = (i−1)u + ρ + σ` for `[G,R] = Rⁱ` (kernel, any field).
* `finDirData_of_root` : a root `λ ≠ 0` of `r = dh R` with `u t = v s` gives the full case-(2) data
  `FinDirData` (ϑ = s, t' = s(i−1) − t, s ≤ N₁) — paper l.763–795, all steps in the kernel.
* `finDir312_of_root` : `Root2b K ∧ Case3 K ⇒ FinDir312 K` (char 0), where
  `Root2b` = "some linear factor z − λ of r has u t = v s" (paper l.756–762: Lemma "maximo grado"
  + exclusion of case (1) by the Moreover clause) and `Case3` = the λ = 0 branch (paper l.796ff).
-/
import W35P43.Gap
import W35P43.Prop21

set_option autoImplicit false

namespace W35P43
open W32P43 W33P43 W34P43

/-- **[GGV1] Prop 1.13 (degree form)** (kernel, any field): `[G,R] = Rⁱ`, `R ≠ 0`, `R`, `G`
homogeneous of degrees `u`, `v` ⇒ `v = (i−1)u + ρ + σ`. -/
theorem prop113 {K : Type} [Field K] {ρ σ u v : ℤ} {R G : MvPolynomial (Fin 2) K}
    (hR : HomD K ρ σ u R) (hG : HomD K ρ σ v G) (hR0 : R ≠ 0) (i : ℕ) (h : Jac K G R = R ^ i) :
    v = ((i : ℤ) - 1) * u + ρ + σ := by
  have hRw := (homD_iff ρ σ u R).mp hR
  have hGw := (homD_iff ρ σ v G).mp hG
  have h1 : MvPolynomial.IsWeightedHomogeneous (![ρ, σ] : Fin 2 → ℤ)
      (MvPolynomial.pderiv 0 G * MvPolynomial.pderiv 1 R) (v + u - ρ - σ) :=
    W14Z.hom_congr ((W14Z.hom_pderiv _ hGw 0).mul (W14Z.hom_pderiv _ hRw 1))
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have h2 : MvPolynomial.IsWeightedHomogeneous (![ρ, σ] : Fin 2 → ℤ)
      (MvPolynomial.pderiv 1 G * MvPolynomial.pderiv 0 R) (v + u - ρ - σ) :=
    W14Z.hom_congr ((W14Z.hom_pderiv _ hGw 1).mul (W14Z.hom_pderiv _ hRw 0))
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have e : Jac K G R = MvPolynomial.pderiv 0 G * MvPolynomial.pderiv 1 R +
      MvPolynomial.C (-1 : K) * (MvPolynomial.pderiv 1 G * MvPolynomial.pderiv 0 R) := by
    unfold Jac
    rw [map_neg, map_one]
    ring
  have hJ : MvPolynomial.IsWeightedHomogeneous (![ρ, σ] : Fin 2 → ℤ) (Jac K G R) (v + u - ρ - σ) := by
    rw [e]
    exact h1.add (W14Z.hom_congr ((MvPolynomial.isWeightedHomogeneous_C _ (-1 : K)).mul h2)
      (zero_add _))
  rw [h] at hJ
  have hne : R ^ i ≠ 0 := pow_ne_zero _ hR0
  have := MvPolynomial.IsWeightedHomogeneous.inj_right hne hJ (hRw.pow i)
  rw [nsmul_eq_mul] at this
  linarith

/-- **case-(2) data from a nonzero root** (kernel, char 0). -/
theorem finDirData_of_root {K : Type} [Field K] [CharZero K] {ρ σ α β α' β' u v : ℤ}
    (hdir : InDir ρ σ) {R G : MvPolynomial (Fin 2) K} {i : ℕ} (hR : HomD K ρ σ u R)
    (hG : HomD K ρ σ v G) (hse : StEn K R (α, β) (α', β')) (h : Jac K G R = R ^ i)
    (hu : 0 < ρ * α + σ * β + ρ + σ) (l : K) (hl : l ≠ 0)
    (hs : 0 < (dh R).rootMultiplicity l)
    (hut : (v : K) * ((dh R).rootMultiplicity l : K) - (u : K) * ((dh G).rootMultiplicity l : K) = 0) :
    FinDirData ρ σ α β α' β' := by
  obtain ⟨hg1, hρ, hρσ⟩ := hdir
  obtain ⟨⟨ms, hms, hmse⟩, ⟨me, hme, hmee⟩, hall⟩ := hse
  have hR0 : R ≠ 0 := fun h0 => by rw [h0] at hms; simp at hms
  generalize hsd : (dh R).rootMultiplicity l = s at hs hut
  generalize htd : (dh G).rootMultiplicity l = t at hut
  -- u = ρα + σβ, and the edge equation
  have hms' := hR ms hms
  have hme' := hR me hme
  simp only [Prod.mk.injEq] at hmse hmee
  rw [hmse.1, hmse.2] at hms'
  rw [hmee.1, hmee.2] at hme'
  have hv := prop113 hR hG hR0 i h
  have hutZ : v * s - u * t = 0 := by
    have : ((v * s - u * t : ℤ) : K) = 0 := by push_cast; exact hut
    exact_mod_cast this
  -- rootStep over ℚ
  have hρσq : (ρ : ℚ) + σ < 0 := by exact_mod_cast hρσ
  have h1q : (0 : ℚ) < u + ρ + σ := by
    have : (0 : ℤ) < u + ρ + σ := by linarith
    exact_mod_cast this
  have huq : (0 : ℚ) < u := by linarith
  have hvq : (v : ℚ) = ((i : ℚ) - 1) * u + ρ + σ := by exact_mod_cast hv
  have hutq : (u : ℚ) * t = v * s := by
    have : (u : ℤ) * t = v * s := by linarith
    exact_mod_cast this
  have hstq : (u : ℚ) = ρ * α + σ * β := by exact_mod_cast hms'.symm
  obtain ⟨A, B, Cq⟩ := rootStep huq hs hρσq h1q hvq hutq hstq
  set T : ℤ := (s : ℤ) * ((i : ℤ) - 1) - t with hT
  have hTq : ((T : ℤ) : ℚ) = (s : ℚ) * ((i : ℚ) - 1) - t := by rw [hT]; push_cast; ring
  rw [← hTq] at A B Cq
  have hT0 : 0 < T := by exact_mod_cast A
  have hTs : T < s := by exact_mod_cast B
  have hTd : ρ * (T * α + s) + σ * (T * β + s) = 0 := by exact_mod_cast Cq
  -- s ≤ N₁ via finStep_2c
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ρ := ⟨ρ.toNat, Int.toNat_of_nonneg hρ.le⟩
  have hk0 : 0 < k := by omega
  rw [← hk] at hR hg1
  have hb := finStep_2c hk0 hg1 hR hR0
    ⟨⟨ms, hms, by rw [hmse.1, hmse.2]⟩, ⟨me, hme, by rw [hmee.1, hmee.2]⟩, hall⟩ l hl
  rw [hsd] at hb
  try dsimp only at hb
  rw [hk] at hb hR
  -- edge equation ⇒ β' − β = ρN, α' − α = −σN
  have hedge : ρ * (α' - α) + σ * (β' - β) = 0 := by linarith
  have hdv : ρ ∣ σ * (β' - β) := ⟨-(α' - α), by linear_combination hedge⟩
  have hg1' : Int.gcd ρ σ = 1 := by rw [← hk]; exact hg1
  obtain ⟨N, hN⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdv hg1'
  have hα : α' - α = -σ * N := by
    have : ρ * (α' - α) = ρ * (-σ * N) := by rw [hN] at hedge; linear_combination hedge
    exact mul_left_cancel₀ hρ.ne' this
  have hsN : (s : ℤ) ≤ N := by
    have : (s : ℤ) * ρ ≤ ρ * N := by rw [← hN]; exact hb
    nlinarith
  have hspos : (0 : ℤ) < s := by exact_mod_cast hs
  have hNpos : 0 < N := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = N := ⟨N.toNat, Int.toNat_of_nonneg hNpos.le⟩
  have hgcd : N ≤ (Int.gcd (α' - α) (β' - β) : ℤ) := by
    have d1 : (n : ℤ) ∣ α' - α := ⟨-σ, by rw [hα, hn]; ring⟩
    have d2 : (n : ℤ) ∣ β' - β := ⟨ρ, by rw [hN, hn]; ring⟩
    have hd : (n : ℤ) ∣ (Int.gcd (α' - α) (β' - β) : ℤ) := Int.natCast_dvd_natCast.mpr (Int.dvd_gcd d1 d2)
    rw [← hn]
    have hpos : (0 : ℤ) < (Int.gcd (α' - α) (β' - β) : ℤ) := by
      have : β' - β ≠ 0 := by rw [hN]; exact mul_ne_zero hρ.ne' hNpos.ne'
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ this
    exact Int.le_of_dvd hpos hd
  refine ⟨s, T.toNat, by omega, by omega, ?_, Or.inl ?_⟩
  · rw [Int.toNat_of_nonneg hT0.le]
    exact hTd
  · have : (s : ℤ) ≤ (Int.gcd (α' - α) (β' - β) : ℤ) := le_trans hsN hgcd
    exact_mod_cast this

/-- **NAMED PREMISE (paper hand step l.756–762)**: for every witness in the scope of `FinDir312`,
some linear factor `z − λ` of `r = dh R` has `u t = v s` (in `K`). -/
def Root2b (K : Type) [Field K] [CharZero K] : Prop :=
  ∀ (ρ σ α β α' β' u v : ℤ) (R G : MvPolynomial (Fin 2) K) (i : ℕ), InDir ρ σ → 0 < i →
    HomD K ρ σ u R → HomD K ρ σ v G → StEn K R (α, β) (α', β') → (α, β) ≠ (α', β') →
    Jac K G R = R ^ i → 0 < ρ * α + σ * β + ρ + σ → α' - 2 * β' ≤ 0 →
    ∃ l : K, 0 < (dh R).rootMultiplicity l ∧
      (v : K) * ((dh R).rootMultiplicity l : K) - (u : K) * ((dh G).rootMultiplicity l : K) = 0

/-- **NAMED PREMISE (paper case (3), l.796ff)**: the λ = 0 branch gives the data. -/
def Case3 (K : Type) [Field K] [CharZero K] : Prop :=
  ∀ (ρ σ α β α' β' u v : ℤ) (R G : MvPolynomial (Fin 2) K) (i : ℕ), InDir ρ σ → 0 < i →
    HomD K ρ σ u R → HomD K ρ σ v G → StEn K R (α, β) (α', β') → (α, β) ≠ (α', β') →
    Jac K G R = R ^ i → 0 < ρ * α + σ * β + ρ + σ → α' - 2 * β' ≤ 0 →
    0 < (dh R).rootMultiplicity 0 →
    (v : K) * ((dh R).rootMultiplicity 0 : K) - (u : K) * ((dh G).rootMultiplicity 0 : K) = 0 →
    FinDirData ρ σ α β α' β'

/-- **`FinDir312` reduced** (kernel, char 0): `Root2b K ∧ Case3 K ⇒ FinDir312 K`. -/
theorem finDir312_of_root {K : Type} [Field K] [CharZero K] (h2 : Root2b K) (h3 : Case3 K) :
    FinDir312 K := by
  intro ρ σ α β α' β' hdir hw hu h12
  obtain ⟨R, G, d, e, i, hi, hR, hG, hse, hne, hJ⟩ := hw
  obtain ⟨l, hs, hut⟩ := h2 ρ σ α β α' β' d e R G i hdir hi hR hG hse hne hJ hu h12
  by_cases hl : l = 0
  · subst hl
    exact h3 ρ σ α β α' β' d e R G i hdir hi hR hG hse hne hJ hu h12 hs hut
  · exact finDirData_of_root hdir hR hG hse hJ hu l hl hs hut

end W35P43
