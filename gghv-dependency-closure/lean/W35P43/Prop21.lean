/-
W35-P43 — [GGV1] (arXiv:1401.1784v3) Prop 2.1(2) (`\label{P y Q alineados}`, TeX l.514), POLYNOMIAL
CASE (P, Q ∈ L = K[x,y], i.e. l = 1), in characteristic 0, with (τ,μ) ≠ (0,0).  FRESH CODE.
Route: the paper's (2b) is `W14Z.vdE_10_2_4` (vdE Lemma 10.2.4, E98-corrected, kernel, W14-ZAR) read
through `HomD ↔ IsWeightedHomogeneous ![ρ,σ]` and `Jac = W13Z.br` (definitional).  (2a) is derived
from (2b) with coprime exponents.  Counter-pairs (kernel) show each hypothesis is needed.
-/
import W14Z_Homog
import W34P43.Paper

set_option autoImplicit false

namespace W35P43
open W32P43 W34P43 MvPolynomial

/-- `weight ![ρ,σ] m = ρ·m₀ + σ·m₁`. -/
theorem weight_two (ρ σ : ℤ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (![ρ, σ] : Fin 2 → ℤ) m = ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, nsmul_eq_mul]
  ring

/-- the W34 encoding `HomD` is Mathlib's weighted homogeneity for the weight `![ρ,σ]`. -/
theorem homD_iff {K : Type} [Field K] (ρ σ d : ℤ) (R : MvPolynomial (Fin 2) K) :
    HomD K ρ σ d R ↔ IsWeightedHomogeneous (![ρ, σ] : Fin 2 → ℤ) R d := by
  constructor
  · intro h m hm
    rw [weight_two]
    exact h m (mem_support_iff.mpr hm)
  · intro h m hm
    rw [← weight_two]
    exact h (mem_support_iff.mp hm)

/-- `W32P43.Jac` and `W13Z.br` are the same bracket (definitional). -/
theorem jac_eq_br {K : Type} [Field K] [CharZero K] (P Q : MvPolynomial (Fin 2) K) :
    Jac K P Q = W13Z.br P Q := rfl

/-- the common conclusion of Prop 2.1(2b): `P = c₁Rⁿ¹`, `Q = c₂Rⁿ²` for one `R`, `cᵢ ≠ 0`. -/
def Concl (K : Type) [Field K] (P Q : MvPolynomial (Fin 2) K) : Prop :=
  ∃ R : MvPolynomial (Fin 2) K, (∃ c₁ : K, ∃ n₁ : ℕ, c₁ ≠ 0 ∧ P = C c₁ * R ^ n₁) ∧
    (∃ c₂ : K, ∃ n₂ : ℕ, c₂ ≠ 0 ∧ Q = C c₂ * R ^ n₂)

/-- **[GGV1] Prop 2.1(2b), polynomial case** (kernel). Char 0; `P, Q` nonzero and
`(ρ,σ)`-homogeneous of degrees `τ, μ`; `[P,Q] = 0`; `(τ,μ) ≠ (0,0)`.  Then `P = c₁Rⁿ¹`,
`Q = c₂Rⁿ²` with `R` homogeneous of degree `δ ≠ 0`, `τ = n₁δ`, `μ = n₂δ`, `nᵢ ∈ ℕ₀`. -/
theorem prop21_2b {K : Type} [Field K] [CharZero K] {ρ σ τ μ : ℤ} {P Q : MvPolynomial (Fin 2) K}
    (hP : HomD K ρ σ τ P) (hQ : HomD K ρ σ μ Q) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPQ : Jac K P Q = 0) (hτμ : (τ, μ) ≠ (0, 0)) :
    ∃ R : MvPolynomial (Fin 2) K, ∃ δ : ℤ, HomD K ρ σ δ R ∧ δ ≠ 0 ∧
      (∃ c₁ : K, ∃ n₁ : ℕ, c₁ ≠ 0 ∧ P = C c₁ * R ^ n₁ ∧ τ = n₁ * δ) ∧
      (∃ c₂ : K, ∃ n₂ : ℕ, c₂ ≠ 0 ∧ Q = C c₂ * R ^ n₂ ∧ μ = n₂ * δ) := by
  have hde : τ ≠ 0 ∨ μ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hτμ (by rw [h.1, h.2])
  have hPw := (homD_iff ρ σ τ P).mp hP
  have hQw := (homD_iff ρ σ μ Q).mp hQ
  obtain ⟨R, δ, hR, hδ, ⟨c₁, n₁, hc₁, h1⟩, ⟨c₂, n₂, hc₂, h2⟩, -⟩ :=
    W14Z.vdE_10_2_4 (![ρ, σ] : Fin 2 → ℤ) hPw hQw hP0 hQ0 (by rw [← jac_eq_br]; exact hPQ) hde
  refine ⟨R, δ, (homD_iff ρ σ δ R).mpr hR, hδ, ⟨c₁, n₁, hc₁, h1, ?_⟩, ⟨c₂, n₂, hc₂, h2, ?_⟩⟩
  · have hh : IsWeightedHomogeneous (![ρ, σ] : Fin 2 → ℤ) (C c₁ * R ^ n₁) (0 + n₁ • δ) :=
      (isWeightedHomogeneous_C _ c₁).mul (hR.pow n₁)
    rw [← h1] at hh
    have := IsWeightedHomogeneous.inj_right hP0 hPw hh
    rw [this, zero_add, nsmul_eq_mul]
  · have hh : IsWeightedHomogeneous (![ρ, σ] : Fin 2 → ℤ) (C c₂ * R ^ n₂) (0 + n₂ • δ) :=
      (isWeightedHomogeneous_C _ c₂).mul (hR.pow n₂)
    rw [← h2] at hh
    have := IsWeightedHomogeneous.inj_right hQ0 hQw hh
    rw [this, zero_add, nsmul_eq_mul]

/-- (2b) ⇒ the common-power conclusion `Concl`. -/
theorem prop21_concl {K : Type} [Field K] [CharZero K] {ρ σ τ μ : ℤ} {P Q : MvPolynomial (Fin 2) K}
    (hP : HomD K ρ σ τ P) (hQ : HomD K ρ σ μ Q) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPQ : Jac K P Q = 0) (hτμ : (τ, μ) ≠ (0, 0)) : Concl K P Q := by
  obtain ⟨R, -, -, -, ⟨c₁, n₁, hc₁, h1, -⟩, ⟨c₂, n₂, hc₂, h2, -⟩⟩ := prop21_2b hP hQ hP0 hQ0 hPQ hτμ
  exact ⟨R, ⟨c₁, n₁, hc₁, h1⟩, ⟨c₂, n₂, hc₂, h2⟩⟩

/-- **sign clause** (kernel): in `L = K[x,y]` the case `μτ < 0` cannot occur, i.e. `τμ ≥ 0`
(the paper's "if μτ ≥ 0 then m, n ∈ ℕ₀" is automatic for polynomials). -/
theorem prop21_sign {K : Type} [Field K] [CharZero K] {ρ σ τ μ : ℤ} {P Q : MvPolynomial (Fin 2) K}
    (hP : HomD K ρ σ τ P) (hQ : HomD K ρ σ μ Q) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPQ : Jac K P Q = 0) : 0 ≤ τ * μ := by
  by_cases hτμ : (τ, μ) = (0, 0)
  · simp only [Prod.mk.injEq] at hτμ
    rw [hτμ.1, zero_mul]
  obtain ⟨R, δ, -, -, ⟨c₁, n₁, -, -, h1⟩, ⟨c₂, n₂, -, -, h2⟩⟩ := prop21_2b hP hQ hP0 hQ0 hPQ hτμ
  have : τ * μ = ((n₁ : ℤ) * n₂) * (δ * δ) := by rw [h1, h2]; ring
  rw [this]
  exact mul_nonneg (by positivity) (mul_self_nonneg δ)

/-- **[GGV1] Prop 2.1(2a), polynomial case** (kernel): `P^n = α Q^m` with `m, n` coprime,
`nτ = mμ`, `α ≠ 0`. (Coprime forces `(n,m) ≠ (0,0)`.) -/
theorem prop21_2a {K : Type} [Field K] [CharZero K] {ρ σ τ μ : ℤ} {P Q : MvPolynomial (Fin 2) K}
    (hP : HomD K ρ σ τ P) (hQ : HomD K ρ σ μ Q) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPQ : Jac K P Q = 0) (hτμ : (τ, μ) ≠ (0, 0)) :
    ∃ α : K, α ≠ 0 ∧ ∃ n m : ℕ, Nat.Coprime n m ∧ (n : ℤ) * τ = m * μ ∧ P ^ n = C α * Q ^ m := by
  obtain ⟨R, δ, -, -, ⟨c₁, n₁, hc₁, h1, hτ⟩, ⟨c₂, n₂, hc₂, h2, hμ⟩⟩ :=
    prop21_2b hP hQ hP0 hQ0 hPQ hτμ
  rcases Nat.eq_zero_or_pos (Nat.gcd n₁ n₂) with hg | hg
  · exfalso
    obtain ⟨e1, e2⟩ := Nat.gcd_eq_zero_iff.mp hg
    apply hτμ
    rw [hτ, hμ, e1, e2]
    simp
  have key : n₁ * (n₂ / Nat.gcd n₁ n₂) = n₂ * (n₁ / Nat.gcd n₁ n₂) := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right n₁ n₂),
      ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left n₁ n₂), mul_comm]
  refine ⟨c₁ ^ (n₂ / Nat.gcd n₁ n₂) / c₂ ^ (n₁ / Nat.gcd n₁ n₂),
    div_ne_zero (pow_ne_zero _ hc₁) (pow_ne_zero _ hc₂),
    n₂ / Nat.gcd n₁ n₂, n₁ / Nat.gcd n₁ n₂, ?_, ?_, ?_⟩
  · have := Nat.coprime_div_gcd_div_gcd hg
    exact Nat.Coprime.symm this
  · have k2 : ((n₁ * (n₂ / Nat.gcd n₁ n₂) : ℕ) : ℤ) = ((n₂ * (n₁ / Nat.gcd n₁ n₂) : ℕ) : ℤ) := by
      rw [key]
    simp only [Nat.cast_mul] at k2
    rw [hτ, hμ]
    linear_combination δ * k2
  · rw [h1, h2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, key, ← map_pow, ← map_pow, ← mul_assoc,
      ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hc₂)]

/-! ## Counter-pairs: each hypothesis is needed (kernel) -/

/-- symmetric form of `Concl`. -/
theorem concl_symm {K : Type} [Field K] {P Q : MvPolynomial (Fin 2) K} (h : Concl K P Q) :
    Concl K Q P := by
  obtain ⟨R, h1, h2⟩ := h
  exact ⟨R, h2, h1⟩

/-- evaluation obstruction: if `Q(p) = 0`, `P(p) ≠ 0` and `P(p) ≠ P(q)` then `¬ Concl K P Q`. -/
theorem not_concl {K : Type} [Field K] (P Q : MvPolynomial (Fin 2) K) (p q : Fin 2 → K)
    (hQp : eval p Q = 0) (hPp : eval p P ≠ 0) (hPq : eval p P ≠ eval q P) : ¬ Concl K P Q := by
  rintro ⟨R, ⟨c₁, n₁, hc₁, h1⟩, ⟨c₂, n₂, hc₂, h2⟩⟩
  have e2 : c₂ * eval p R ^ n₂ = 0 := by
    have := congrArg (eval p) h2
    simp only [map_mul, map_pow, eval_C] at this
    rw [← this, hQp]
  have hpw : eval p R ^ n₂ = 0 := (mul_eq_zero.mp e2).resolve_left hc₂
  have hR : eval p R = 0 := by
    rcases n₂ with _ | n
    · simp at hpw
    · exact (pow_eq_zero_iff (Nat.succ_ne_zero n)).mp hpw
  rcases n₁ with _ | n
  · apply hPq
    rw [h1]
    simp
  · apply hPp
    rw [h1]
    simp [hR]

end W35P43
