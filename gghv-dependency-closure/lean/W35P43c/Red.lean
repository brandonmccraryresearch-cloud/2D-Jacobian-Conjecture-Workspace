/-
W35-P43c — Target 3: a sharper reduced form of `GenCore K (PLpaper K)` (the P1 reading).  FRESH CODE.

In [GGV2] (arXiv:1605.09430) the witness clause (condition (8) of Def "cadena admisible", the `Wit`
predicate of `W34P43.Paper`) is produced, edge by edge, by Remark "parte inferior" (TeX l.924) from
Prop "existe R", Cor "R0" and Prop "corchete que da potencia de R0" via Cor "[G,R]=R^i" (TeX l.455–477).
The last step is pure algebra; it is proved here in the kernel (`wit_of_bp`), so the witness clause
may be replaced by its INPUT `BP` (the conclusion of Prop "corchete…" together with
`ℓP = λ R^m`, `R = R0^q`, `m ≥ 2`).  This gives a premise `GenCore K (PLbp K)` that implies
`GenCore K (PLpaper K)` (`genCore_paper_of_bp`) and the Prop 4.3 ≤ 150 form (`prop43_le150_bp`).
The reduction is an implication (the premise is carried), NOT a discharge.
-/
import W35P43c.Items
import W35P43.Cons
import W35P43.Prop21
import W35P43.Counter

set_option autoImplicit false

namespace W35P43c
open MvPolynomial W31P43 W32P43 W33P43 W34P43 W35P43

section
variable {K : Type} [Field K]

/-- `[L, R^n] = n R^{n-1} [L,R]`. -/
theorem jac_pow_right (L R : MvPolynomial (Fin 2) K) (n : ℕ) :
    Jac K L (R ^ n) = (n : MvPolynomial (Fin 2) K) * R ^ (n - 1) * Jac K L R := by
  unfold Jac
  simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  ring

/-- `[L, C c * R] = C c * [L, R]`. -/
theorem jac_C_mul_right (L R : MvPolynomial (Fin 2) K) (c : K) :
    Jac K L (C c * R) = C c * Jac K L R := by
  unfold Jac
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
  ring

/-- `[C c * L, R] = C c * [L, R]`. -/
theorem jac_C_mul_left (L R : MvPolynomial (Fin 2) K) (c : K) :
    Jac K (C c * L) R = C c * Jac K L R := by
  unfold Jac
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
  ring

/-- two powers of one polynomial commute for the bracket. -/
theorem jac_pow_pow (R : MvPolynomial (Fin 2) K) (a b : ℕ) : Jac K (R ^ a) (R ^ b) = 0 := by
  unfold Jac
  simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  ring

theorem natCast_ne_zero_mv [CharZero K] {n : ℕ} (hn : n ≠ 0) : (n : MvPolynomial (Fin 2) K) ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff 0) h
  simp at this
  exact hn this

/-- **[GGV2] Cor "[G,R]=R^i", algebraic core (kernel).**  If `R = R0^q` (`R0 ≠ 0`, `q ≥ 1`), `m ≥ 2`,
`λ, μ ≠ 0` and `[L, λ R^m] = μ R0^s`, then `G := (λ m/μ) L R0^t` satisfies `[G,R] = R^i` with
`i = (s+1)(m-1) > 0` (`j = s+2`, `t = j q (m-1) − s`). -/
theorem cor_GR [CharZero K] {R0 L : MvPolynomial (Fin 2) K} (hR0 : R0 ≠ 0) {q m s : ℕ} (hq : 1 ≤ q)
    (hm : 2 ≤ m) {la mu : K} (hla : la ≠ 0) (hmu : mu ≠ 0)
    (h : Jac K L (C la * (R0 ^ q) ^ m) = C mu * R0 ^ s) :
    Jac K (C (la * mu⁻¹ * (m : K)) * L * R0 ^ ((s + 2) * (q * (m - 1)) - s)) (R0 ^ q) =
      (R0 ^ q) ^ ((s + 1) * (m - 1)) := by
  set t := (s + 2) * (q * (m - 1)) - s with ht
  have hqm : 1 ≤ q * (m - 1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hle : s ≤ (s + 2) * (q * (m - 1)) := by
    have := Nat.mul_le_mul_left (s + 2) hqm
    omega
  have hts : t + s = (s + 2) * (q * (m - 1)) := by omega
  set R := R0 ^ q
  -- the bracket of G with R
  have hG : Jac K (C (la * mu⁻¹ * (m : K)) * L * R0 ^ t) R =
      C (la * mu⁻¹ * (m : K)) * R0 ^ t * Jac K L R := by
    rw [jac_mul_left, jac_C_mul_left, jac_pow_pow]
    ring
  have h2 : C la * ((m : MvPolynomial (Fin 2) K) * R ^ (m - 1) * Jac K L R) = C mu * R0 ^ s := by
    rw [← jac_pow_right, ← jac_C_mul_right]; exact h
  have hRne : R ≠ 0 := pow_ne_zero _ hR0
  have hcanc : (m : MvPolynomial (Fin 2) K) * R ^ (m - 1) ≠ 0 :=
    mul_ne_zero (natCast_ne_zero_mv (by omega)) (pow_ne_zero _ hRne)
  apply mul_left_cancel₀ hcanc
  rw [hG]
  have hCm : (m : MvPolynomial (Fin 2) K) = C (m : K) := (map_natCast C m).symm
  have key : (m : MvPolynomial (Fin 2) K) * R ^ (m - 1) *
      (C (la * mu⁻¹ * (m : K)) * R0 ^ t * Jac K L R) =
      C (mu⁻¹ * (m : K)) * R0 ^ t * (C la * ((m : MvPolynomial (Fin 2) K) * R ^ (m - 1) * Jac K L R)) := by
    simp only [map_mul]; ring
  rw [key, h2]
  have hpow : R ^ (m - 1) * R ^ ((s + 1) * (m - 1)) = R0 ^ (t + s) := by
    rw [← pow_add, ← pow_mul, hts]
    congr 1
    have : m - 1 + (s + 1) * (m - 1) = (s + 2) * (m - 1) := by ring
    rw [this]; ring
  calc C (mu⁻¹ * (m : K)) * R0 ^ t * (C mu * R0 ^ s)
      = C (mu⁻¹ * mu) * (m : MvPolynomial (Fin 2) K) * R0 ^ (t + s) := by
        rw [hCm, pow_add]; simp only [map_mul]; ring
    _ = (m : MvPolynomial (Fin 2) K) * (R ^ (m - 1) * R ^ ((s + 1) * (m - 1))) := by
        rw [inv_mul_cancel₀ hmu, map_one, one_mul, hpow]
    _ = (m : MvPolynomial (Fin 2) K) * R ^ (m - 1) * R ^ ((s + 1) * (m - 1)) := by ring

end

section
variable (K : Type) [Field K]

/-- **the input of Cor "[G,R]=R^i" on one edge** ([GGV2] Prop "existe R" + Cor "R0" +
Prop "corchete que da potencia de R0"): `R = R0^q` homogeneous with st/en `(st,en)`, `st ≠ en`, and a
homogeneous `L` with `[L, λ R^m] = μ R0^s`, `m ≥ 2`, `λ, μ ≠ 0`. -/
def BP (ρ σ : ℤ) (st en : ℤ × ℤ) : Prop :=
  ∃ (R0 L : MvPolynomial (Fin 2) K) (d e : ℤ) (q m s : ℕ) (la mu : K), R0 ≠ 0 ∧ 1 ≤ q ∧ 2 ≤ m ∧
    la ≠ 0 ∧ mu ≠ 0 ∧ HomD K ρ σ d R0 ∧ HomD K ρ σ e L ∧ StEn K (R0 ^ q) st en ∧ st ≠ en ∧
    Jac K L (C la * (R0 ^ q) ^ m) = C mu * R0 ^ s

/-- admissible-chain end points with the witness clause replaced by its input `BP`. -/
inductive AdmBP : ℤ → ℤ → Prop
  | base (l : ℤ) (hl : 1 ≤ l) : AdmBP l 0
  | step {α β α' β' ρ σ : ℤ} : AdmBP α β → InDir ρ σ → BP K ρ σ (α, β) (α', β') →
      0 < α' - β' → ρ ≤ ρ * α' + σ * β' → AdmBP α' β'

def PLbp (a b : ℤ) : Prop := AdmBP K a b

end

variable {K : Type} [Field K] [CharZero K]

/-- **`BP ⇒ Wit`** (kernel, char 0). -/
theorem wit_of_bp {ρ σ : ℤ} {st en : ℤ × ℤ} (h : BP K ρ σ st en) : Wit K ρ σ st en := by
  obtain ⟨R0, L, d, e, q, m, s, la, mu, hR0, hq, hm, hla, hmu, hdR, heL, hse, hne, hJ⟩ := h
  refine ⟨R0 ^ q, C (la * mu⁻¹ * (m : K)) * L * R0 ^ ((s + 2) * (q * (m - 1)) - s), q • d,
    0 + e + ((s + 2) * (q * (m - 1)) - s) • d, (s + 1) * (m - 1),
    Nat.mul_pos (by omega) (by omega), ?_, ?_, hse, hne, cor_GR hR0 hq hm hla hmu hJ⟩
  · rw [homD_iff] at hdR ⊢
    exact hdR.pow q
  · rw [homD_iff] at hdR heL ⊢
    exact ((isWeightedHomogeneous_C _ _).mul heL).mul (hdR.pow _)

/-- `PLbp ⊆ PLpaper` (kernel, char 0). -/
theorem plbp_sub_paper : ∀ a b : ℤ, PLbp K a b → PLpaper K a b := by
  intro a b h
  induction h with
  | base l hl => exact AdmP.base l hl
  | step _ hd hb hpos hv ih => exact AdmP.step ih hd (wit_of_bp hb) hpos hv

/-- **reduction of the P1 premise** (kernel, char 0): `GenCore K (PLbp K) → GenCore K (PLpaper K)`.
CONDITIONAL (the premise is carried). -/
theorem genCore_paper_of_bp (hG : GenCore K (PLbp K)) : GenCore K (PLpaper K) :=
  genCore_mono plbp_sub_paper hG

/-- **[GGHV] Prop 4.3 ≤ 150 form from the reduced premise** (kernel, char 0), CONDITIONAL on
`GenCore K (PLbp K)`. -/
theorem prop43_le150_bp (hG : GenCore K (PLbp K)) {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PLabs c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey :=
  prop43_le150_paper_uc (genCore_paper_of_bp hG) hPQ

end W35P43c

namespace W35P43c
open MvPolynomial W32P43 W34P43 W35P43

/-! ## edge-case test (F-605): the `st ≠ en` clause of `BP` is load-bearing.
At `(ρ,σ) = (1,-2)` (in `InDir`), the monomial `R0 = x` with `q = 1`, `m = 2`, `L = xy`,
`λ = -1`, `μ = 2`, `s = 2` satisfies every other clause of `BP`, but its only st/en pair is
`st = en = (1,0)`. -/

theorem jac_edge : Jac ℚ (X 0 * X 1) (C (-1) * (X 0 ^ 1) ^ 2) = C 2 * (X 0) ^ 2 := by
  have h1 : Jac ℚ (X 0 * X 1) (X 0) = -X 0 := by
    unfold Jac
    simp [pderiv_X, Pi.single_apply, Derivation.leibniz]
  rw [jac_C_mul_right, jac_pow_right]
  simp only [pow_one]
  rw [h1, show (C 2 : MvPolynomial (Fin 2) ℚ) = 2 from map_ofNat C 2, map_neg, map_one]
  push_cast
  ring

theorem stEn_x : StEn ℚ ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 1) (1, 0) (1, 0) := by
  unfold StEn
  rw [pow_one, support_X]
  refine ⟨⟨_, Finset.mem_singleton_self _, by simp⟩, ⟨_, Finset.mem_singleton_self _, by simp⟩, ?_⟩
  intro m hm
  rw [Finset.mem_singleton.mp hm]
  simp

theorem homD_x : HomD ℚ 1 (-2) 1 ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 1) := by
  rw [pow_one]; simpa using homD_X (K := ℚ) 1 (-2) 0

theorem homD_xy : HomD ℚ 1 (-2) (-1) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
  have h := (isWeightedHomogeneous_X ℚ (![1, -2] : Fin 2 → ℤ) 0).mul
    (isWeightedHomogeneous_X ℚ (![1, -2] : Fin 2 → ℤ) 1)
  rw [homD_iff]
  simpa using h

theorem bp_edge_monomial :
    InDir 1 (-2) ∧ (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧ HomD ℚ 1 (-2) 1 ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 1) ∧
      HomD ℚ 1 (-2) (-1) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ∧
      Jac ℚ (X 0 * X 1) (C (-1) * (X 0 ^ 1) ^ 2) = C 2 * (X 0) ^ 2 ∧
      StEn ℚ ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 1) (1, 0) (1, 0) ∧
      (∀ st en : ℤ × ℤ, StEn ℚ ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 1) st en → st = en) := by
  refine ⟨⟨by decide, by norm_num, by norm_num⟩, X_ne_zero 0, homD_x, homD_xy, jac_edge, stEn_x, ?_⟩
  intro st en h
  have hu := stEn_unique (K := ℚ) one_ne_zero homD_x h stEn_x
  rw [hu.1, hu.2]

end W35P43c
