/-
W35-P43c — one-variable lemmas for the dehomogenised main equation of [GGV1] (arXiv:1401.1784v3)
Theorem "central" (`\label{central}`, TeX l.826–853).  FRESH CODE.
After `dh` (x ↦ 1, y ↦ z) the equation `[F, ℓP] = ℓP` with `F` of degree `ρ+σ`, `ℓP` of degree `u`
becomes `a·f·p' − b·p·f' = c·p` (`a = ρ+σ`, `b = u`, `c = ρ`; `W35P43.dehom_heq` with i = 1).
Multiplying by `z` turns `z·q'` into the Euler operator, whose coefficients are `k·q_k`; comparing
the lowest (resp. highest) coefficients gives the two case lemmas `low_main`, `high_main`.
-/
import W35P43.Dehom

set_option autoImplicit false

namespace W35P43c
open Polynomial

section
variable {K : Type*} [Field K]

/-- the Euler operator `z·d/dz` multiplies the k-th coefficient by `k`. -/
theorem coeff_X_mul_derivative (q : K[X]) (k : ℕ) :
    (X * derivative q).coeff k = (k : K) * q.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- product coefficient at the sum of two "lowest" indices. -/
theorem coeff_mul_low (f g : K[X]) (m n : ℕ) (hf : ∀ i < m, f.coeff i = 0)
    (hg : ∀ j < n, g.coeff j = 0) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n ∧ ∀ k < m + n, (f * g).coeff k = 0 := by
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (m, n)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases lt_or_ge x.1 m with h | h
      · rw [hf _ h, zero_mul]
      · have h2 : x.2 < n ∨ x.1 = m := by omega
        rcases h2 with h2 | h2
        · rw [hg _ h2, mul_zero]
        · exact absurd (Prod.ext_iff.mpr ⟨h2, by show x.2 = n; omega⟩) hne
    · intro h
      simp at h
  · intro k hk
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_or_ge x.1 m with h | h
    · rw [hf _ h, zero_mul]
    · rw [hg _ (by omega), mul_zero]

/-- product coefficient at the sum of two "highest" indices. -/
theorem coeff_mul_high (f g : K[X]) (m n : ℕ) (hf : ∀ i, m < i → f.coeff i = 0)
    (hg : ∀ j, n < j → g.coeff j = 0) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n ∧ ∀ k, m + n < k → (f * g).coeff k = 0 := by
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (m, n)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases lt_or_ge m x.1 with h | h
      · rw [hf _ h, zero_mul]
      · have h2 : n < x.2 ∨ x.1 = m := by omega
        rcases h2 with h2 | h2
        · rw [hg _ h2, mul_zero]
        · exact absurd (Prod.ext_iff.mpr ⟨h2, by show x.2 = n; omega⟩) hne
    · intro h
      simp at h
  · intro k hk
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_or_ge m x.1 with h | h
    · rw [hf _ h, zero_mul]
    · rw [hg _ (by omega), mul_zero]

/-- the identity multiplied by `z`, read coefficientwise. -/
theorem coeff_identity {a b c : K} {p f : K[X]}
    (h : C a * f * derivative p - C b * p * derivative f = C c * p) (k : ℕ) :
    a * (f * (X * derivative p)).coeff k - b * (p * (X * derivative f)).coeff k =
      c * (X * p).coeff k := by
  have h2 : C a * (f * (X * derivative p)) - C b * (p * (X * derivative f)) = C c * (X * p) := by
    linear_combination X * h
  have := congrArg (fun q => q.coeff k) h2
  simpa only [coeff_sub, coeff_C_mul] using this

/-- **lowest-coefficient lemma** (kernel).  `a f p' − b p f' = c p`, `c ≠ 0`; `s` = lowest index of
`p`, `t` = lowest index of `f`.  Then `t = 1` and `(a s − b)·f₁ = c`, or `t = 0` and `a s = 0`. -/
theorem low_main {a b c : K} {p f : K[X]} (hc : c ≠ 0)
    (h : C a * f * derivative p - C b * p * derivative f = C c * p)
    {s t : ℕ} (hps : p.coeff s ≠ 0) (hpl : ∀ k < s, p.coeff k = 0)
    (hft : f.coeff t ≠ 0) (hfl : ∀ k < t, f.coeff k = 0) :
    (t = 1 ∧ (a * s - b) * f.coeff 1 = c) ∨ (t = 0 ∧ a * s = 0) := by
  have hEp : ∀ k < s, (X * derivative p).coeff k = 0 := fun k hk => by
    rw [coeff_X_mul_derivative, hpl k hk, mul_zero]
  have hEf : ∀ k < t, (X * derivative f).coeff k = 0 := fun k hk => by
    rw [coeff_X_mul_derivative, hfl k hk, mul_zero]
  obtain ⟨A1, A2⟩ := coeff_mul_low f (X * derivative p) t s hfl hEp
  obtain ⟨B1, B2⟩ := coeff_mul_low p (X * derivative f) s t hpl hEf
  rw [coeff_X_mul_derivative] at A1 B1
  have hXp : ∀ k ≤ s, (X * p).coeff k = 0 := by
    intro k hk
    rcases k with _ | j
    · exact coeff_X_mul_zero p
    · rw [coeff_X_mul]; exact hpl j (by omega)
  rcases Nat.lt_or_ge t 2 with ht | ht
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · right
      refine ⟨rfl, ?_⟩
      have e := coeff_identity h s
      rw [zero_add] at A1
      rw [add_zero] at B1
      rw [A1, B1, hXp s le_rfl] at e
      have e2 : (a * s) * (f.coeff 0 * p.coeff s) = 0 := by
        push_cast at e
        linear_combination e
      exact (mul_eq_zero.mp e2).resolve_right (mul_ne_zero hft hps)
    · left
      refine ⟨rfl, ?_⟩
      have e := coeff_identity h (s + 1)
      rw [add_comm 1 s] at A1
      rw [A1, B1, coeff_X_mul] at e
      have e2 : p.coeff s * ((a * s - b) * f.coeff 1 - c) = 0 := by
        push_cast at e
        linear_combination e
      have e3 := (mul_eq_zero.mp e2).resolve_left hps
      linear_combination e3
  · exfalso
    have e := coeff_identity h (s + 1)
    rw [A2 (s + 1) (by omega), B2 (s + 1) (by omega), coeff_X_mul] at e
    have e2 : c * p.coeff s = 0 := by linear_combination (-1 : K) * e
    exact mul_ne_zero hc hps e2

/-- **highest-coefficient lemma** (kernel).  Same identity; `n` = top index of `p`, `t` = top
index of `f`.  Then `t = 1` and `(a n − b)·f₁ = c`, or `t ≥ 2` and `a n − b t = 0`. -/
theorem high_main {a b c : K} {p f : K[X]} (hc : c ≠ 0)
    (h : C a * f * derivative p - C b * p * derivative f = C c * p)
    {n t : ℕ} (hpn : p.coeff n ≠ 0) (hph : ∀ k, n < k → p.coeff k = 0)
    (hft : f.coeff t ≠ 0) (hfh : ∀ k, t < k → f.coeff k = 0) :
    (t = 1 ∧ (a * n - b) * f.coeff 1 = c) ∨ (2 ≤ t ∧ a * n - b * t = 0) := by
  have hEp : ∀ k, n < k → (X * derivative p).coeff k = 0 := fun k hk => by
    rw [coeff_X_mul_derivative, hph k hk, mul_zero]
  have hEf : ∀ k, t < k → (X * derivative f).coeff k = 0 := fun k hk => by
    rw [coeff_X_mul_derivative, hfh k hk, mul_zero]
  obtain ⟨A1, A2⟩ := coeff_mul_high f (X * derivative p) t n hfh hEp
  obtain ⟨B1, B2⟩ := coeff_mul_high p (X * derivative f) n t hph hEf
  rw [coeff_X_mul_derivative] at A1 B1
  rcases Nat.lt_or_ge t 2 with ht | ht
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exfalso
      have e := coeff_identity h (n + 1)
      rw [A2 (n + 1) (by omega), B2 (n + 1) (by omega), coeff_X_mul] at e
      have e2 : c * p.coeff n = 0 := by linear_combination (-1 : K) * e
      exact mul_ne_zero hc hpn e2
    · left
      refine ⟨rfl, ?_⟩
      have e := coeff_identity h (n + 1)
      rw [add_comm 1 n] at A1
      rw [A1, B1, coeff_X_mul] at e
      have e2 : p.coeff n * ((a * n - b) * f.coeff 1 - c) = 0 := by
        push_cast at e
        linear_combination e
      have e3 := (mul_eq_zero.mp e2).resolve_left hpn
      linear_combination e3
  · right
    refine ⟨ht, ?_⟩
    have e := coeff_identity h (n + t)
    have R0 : (X * p).coeff (n + t) = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, n + t = j + 1 := ⟨n + t - 1, by omega⟩
      rw [hj, coeff_X_mul]
      exact hph j (by omega)
    rw [add_comm t n] at A1
    rw [A1, B1, R0] at e
    have e2 : (a * n - b * t) * (f.coeff t * p.coeff n) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp e2).resolve_right (mul_ne_zero hft hpn)

/-- diagonal exclusion at the bottom: `a s = b`, `b ≠ 0`, `c ≠ 0` is impossible (kernel). -/
theorem low_diag {a b c : K} {p f : K[X]} (hc : c ≠ 0) (hb : b ≠ 0)
    (h : C a * f * derivative p - C b * p * derivative f = C c * p)
    {s t : ℕ} (hps : p.coeff s ≠ 0) (hpl : ∀ k < s, p.coeff k = 0)
    (hft : f.coeff t ≠ 0) (hfl : ∀ k < t, f.coeff k = 0) (hab : a * s = b) : False := by
  rcases low_main hc h hps hpl hft hfl with ⟨-, h1⟩ | ⟨-, h0⟩
  · rw [hab, sub_self, zero_mul] at h1
    exact hc h1.symm
  · exact hb (by rw [← hab]; exact h0)

/-- diagonal exclusion at the top: `a n = b`, `b ≠ 0`, `c ≠ 0` is impossible (kernel, char 0). -/
theorem high_diag [CharZero K] {a b c : K} {p f : K[X]} (hc : c ≠ 0) (hb : b ≠ 0)
    (h : C a * f * derivative p - C b * p * derivative f = C c * p)
    {n t : ℕ} (hpn : p.coeff n ≠ 0) (hph : ∀ k, n < k → p.coeff k = 0)
    (hft : f.coeff t ≠ 0) (hfh : ∀ k, t < k → f.coeff k = 0) (hab : a * n = b) : False := by
  rcases high_main hc h hpn hph hft hfh with ⟨-, h1⟩ | ⟨h2t, h2⟩
  · rw [hab, sub_self, zero_mul] at h1
    exact hc h1.symm
  · have e : b * (1 - (t : K)) = 0 := by linear_combination h2 - hab
    have e2 := (mul_eq_zero.mp e).resolve_left hb
    have e3 : (t : K) = 1 := by linear_combination -e2
    have e4 : t = 1 := by exact_mod_cast e3
    omega

end

end W35P43c
