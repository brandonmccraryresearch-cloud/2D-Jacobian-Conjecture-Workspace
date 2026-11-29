/-
W33-P43 item 4 — first [GGV1] corner-theory bricks in the kernel.  FRESH CODE (own namespace).

Source (read-only text): [GGV1] = arXiv:1401.1784, TeX `guccione-papers/tex/1401.1784/main.tex`:
* Remark l.~455–478 (homogeneous decomposition of the bracket, eq. "descomposicion");
* Prop "pr v de un conmutador" l.481: `v_{ρ,σ}([P,Q]) ≤ v(P) + v(Q) − (ρ+σ)`, with equality iff
  `[ℓ(P), ℓ(Q)] ≠ 0`;
* Lemma "v positivos" l.1913 (its first step: a Jacobian pair cannot have v(P)+v(Q) < ρ+σ).

Here, for an integer weight `w : Fin 2 → ℤ` (`w 0 = ρ`, `w 1 = σ`, any signs), a polynomial is split
as `P = Pp + A` with `Pp` `w`-homogeneous of degree `p` (the leading form ℓ_{ρ,σ}(P) when
`Pp ≠ 0`) and every monomial of `A` of `w`-weight `< p`.
* `jac_top`             : `Jac(Pp+A, Qq+B) = Jac(Pp,Qq) + R`, `Jac(Pp,Qq)` homogeneous of degree
                          `p + q − (ρ+σ)`, every monomial of `R` of weight `< p + q − (ρ+σ)`
                          (= Prop "pr v de un conmutador", eq. "descomposicion", top part);
* `keller_top_bracket`  : if `(P,Q)` is Keller (`Jac = c ≠ 0` constant) and
                          `p + q ≠ ρ + σ`, then `[ℓ(P), ℓ(Q)] = Jac(Pp,Qq) = 0`;
* `keller_weight_ge`    : if `(P,Q)` is Keller then `ρ + σ ≤ p + q` (first step of "v positivos");
* `keller_top_needs_ne` : the hypothesis `p + q ≠ ρ + σ` is load-bearing (identity map, w = (1,1)).
-/
import W32P43.GenP

set_option autoImplicit false

namespace W33P43
open MvPolynomial W32P43

variable {K : Type*} [Field K]

/-- every monomial of `f` has `w`-weight `< m` -/
def WLt (w : Fin 2 → ℤ) (f : MvPolynomial (Fin 2) K) (m : ℤ) : Prop :=
  ∀ d, f.coeff d ≠ 0 → Finsupp.weight w d < m

/-- every monomial of `f` has `w`-weight `≤ m` -/
def WLe (w : Fin 2 → ℤ) (f : MvPolynomial (Fin 2) K) (m : ℤ) : Prop :=
  ∀ d, f.coeff d ≠ 0 → Finsupp.weight w d ≤ m

variable {w : Fin 2 → ℤ}

theorem wle_of_hom {f : MvPolynomial (Fin 2) K} {m : ℤ} (h : IsWeightedHomogeneous w f m) :
    WLe w f m := fun _ hd => (h hd).le

theorem wle_of_wlt {f : MvPolynomial (Fin 2) K} {m : ℤ} (h : WLt w f m) : WLe w f m :=
  fun d hd => (h d hd).le

theorem weight_add_single (d : Fin 2 →₀ ℕ) (i : Fin 2) :
    Finsupp.weight w (d + Finsupp.single i 1) = Finsupp.weight w d + w i := by
  rw [map_add, Finsupp.weight_single, one_smul]

theorem coeff_pderiv_ne {f : MvPolynomial (Fin 2) K} {i : Fin 2} {d : Fin 2 →₀ ℕ}
    (h : (pderiv i f).coeff d ≠ 0) : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
  rw [coeff_pderiv] at h
  exact left_ne_zero_of_mul h

theorem wlt_pderiv {f : MvPolynomial (Fin 2) K} {m : ℤ} (i : Fin 2) (h : WLt w f m) :
    WLt w (pderiv i f) (m - w i) := by
  intro d hd
  have := h _ (coeff_pderiv_ne hd)
  rw [weight_add_single] at this
  linarith

theorem wle_pderiv {f : MvPolynomial (Fin 2) K} {m : ℤ} (i : Fin 2) (h : WLe w f m) :
    WLe w (pderiv i f) (m - w i) := by
  intro d hd
  have := h _ (coeff_pderiv_ne hd)
  rw [weight_add_single] at this
  linarith

theorem hom_pderiv {f : MvPolynomial (Fin 2) K} {m : ℤ} (i : Fin 2)
    (h : IsWeightedHomogeneous w f m) : IsWeightedHomogeneous w (pderiv i f) (m - w i) := by
  intro d hd
  have := h (coeff_pderiv_ne hd)
  rw [weight_add_single] at this
  linarith

theorem coeff_mul_ne {f g : MvPolynomial (Fin 2) K} {d : Fin 2 →₀ ℕ} (h : (f * g).coeff d ≠ 0) :
    ∃ a b : Fin 2 →₀ ℕ, a + b = d ∧ f.coeff a ≠ 0 ∧ g.coeff b ≠ 0 := by
  classical
  rw [coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x.1, x.2, Finset.HasAntidiagonal.mem_antidiagonal.mp hx, left_ne_zero_of_mul hne,
    right_ne_zero_of_mul hne⟩

theorem wlt_mul_le {f g : MvPolynomial (Fin 2) K} {m n : ℤ} (hf : WLt w f m) (hg : WLe w g n) :
    WLt w (f * g) (m + n) := by
  intro d hd
  obtain ⟨a, b, rfl, ha, hb⟩ := coeff_mul_ne hd
  rw [map_add]; linarith [hf a ha, hg b hb]

theorem wle_mul_lt {f g : MvPolynomial (Fin 2) K} {m n : ℤ} (hf : WLe w f m) (hg : WLt w g n) :
    WLt w (f * g) (m + n) := by
  intro d hd
  obtain ⟨a, b, rfl, ha, hb⟩ := coeff_mul_ne hd
  rw [map_add]; linarith [hf a ha, hg b hb]

theorem wlt_add {f g : MvPolynomial (Fin 2) K} {m : ℤ} (hf : WLt w f m) (hg : WLt w g m) :
    WLt w (f + g) m := by
  intro d hd
  rw [MvPolynomial.coeff_add] at hd
  by_cases h : f.coeff d = 0
  · rw [h, zero_add] at hd; exact hg d hd
  · exact hf d h

theorem wlt_neg {f : MvPolynomial (Fin 2) K} {m : ℤ} (hf : WLt w f m) : WLt w (-f) m := by
  intro d hd
  rw [coeff_neg, neg_ne_zero] at hd
  exact hf d hd

theorem wlt_sub {f g : MvPolynomial (Fin 2) K} {m : ℤ} (hf : WLt w f m) (hg : WLt w g m) :
    WLt w (f - g) m := by
  rw [sub_eq_add_neg]; exact wlt_add hf (wlt_neg hg)

theorem wlt_congr {f : MvPolynomial (Fin 2) K} {m m' : ℤ} (h : WLt w f m) (e : m = m') :
    WLt w f m' := e ▸ h

/-- **[GGV1] Prop "pr v de un conmutador" / eq. "descomposicion", top part (kernel).** -/
theorem jac_top {Pp Qq A B : MvPolynomial (Fin 2) K} {p q : ℤ}
    (hPp : IsWeightedHomogeneous w Pp p) (hQq : IsWeightedHomogeneous w Qq q)
    (hA : WLt w A p) (hB : WLt w B q) :
    IsWeightedHomogeneous w (Jac K Pp Qq) (p + q - (w 0 + w 1)) ∧
      WLt w (Jac K (Pp + A) (Qq + B) - Jac K Pp Qq) (p + q - (w 0 + w 1)) := by
  have he : ∀ i j : Fin 2, i ≠ j → (w 0 + w 1) = w i + w j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [add_comm]
  constructor
  · unfold Jac
    refine IsWeightedHomogeneous.sub ?_ ?_
    · have := (hom_pderiv 0 hPp).mul (hom_pderiv 1 hQq)
      convert this using 1; ring
    · have := (hom_pderiv 1 hPp).mul (hom_pderiv 0 hQq)
      convert this using 1; ring
  · have hR : Jac K (Pp + A) (Qq + B) - Jac K Pp Qq =
        (pderiv 0 Pp * pderiv 1 B + pderiv 0 A * pderiv 1 Qq + pderiv 0 A * pderiv 1 B) -
        (pderiv 1 Pp * pderiv 0 B + pderiv 1 A * pderiv 0 Qq + pderiv 1 A * pderiv 0 B) := by
      simp only [Jac, map_add]; ring
    rw [hR]
    have e01 : p - w 0 + (q - w 1) = p + q - (w 0 + w 1) := by ring
    have e10 : p - w 1 + (q - w 0) = p + q - (w 0 + w 1) := by ring
    refine wlt_sub (wlt_add (wlt_add ?_ ?_) ?_) (wlt_add (wlt_add ?_ ?_) ?_)
    · exact wlt_congr (wle_mul_lt (wle_pderiv 0 (wle_of_hom hPp)) (wlt_pderiv 1 hB)) e01
    · exact wlt_congr (wlt_mul_le (wlt_pderiv 0 hA) (wle_pderiv 1 (wle_of_hom hQq))) e01
    · exact wlt_congr (wlt_mul_le (wlt_pderiv 0 hA) (wle_pderiv 1 (wle_of_wlt hB))) e01
    · exact wlt_congr (wle_mul_lt (wle_pderiv 1 (wle_of_hom hPp)) (wlt_pderiv 0 hB)) e10
    · exact wlt_congr (wlt_mul_le (wlt_pderiv 1 hA) (wle_pderiv 0 (wle_of_hom hQq))) e10
    · exact wlt_congr (wlt_mul_le (wlt_pderiv 1 hA) (wle_pderiv 0 (wle_of_wlt hB))) e10

/-- **Keller ⇒ the leading forms commute off the critical degree (kernel).**  If
`Jac(P,Q) = c` (a constant) with `P = Pp + A`, `Q = Qq + B` as above and `p + q ≠ ρ + σ`, then
`[ℓ_{ρ,σ}(P), ℓ_{ρ,σ}(Q)] = Jac(Pp,Qq) = 0`. -/
theorem keller_top_bracket {Pp Qq A B : MvPolynomial (Fin 2) K} {p q : ℤ} {c : K}
    (hPp : IsWeightedHomogeneous w Pp p) (hQq : IsWeightedHomogeneous w Qq q)
    (hA : WLt w A p) (hB : WLt w B q) (hJ : Jac K (Pp + A) (Qq + B) = C c)
    (hne : p + q ≠ w 0 + w 1) : Jac K Pp Qq = 0 := by
  obtain ⟨hH, hR⟩ := jac_top hPp hQq hA hB
  ext d
  show (Jac K Pp Qq).coeff d = 0
  by_cases hd : Finsupp.weight w d = p + q - (w 0 + w 1)
  · have hJ' : Jac K Pp Qq = C c - (Jac K (Pp + A) (Qq + B) - Jac K Pp Qq) := by
      rw [hJ]; ring
    rw [hJ', MvPolynomial.coeff_sub, coeff_C]
    have h1 : (Jac K (Pp + A) (Qq + B) - Jac K Pp Qq).coeff d = 0 := by
      by_contra h
      have := hR d h
      omega
    have h2 : d ≠ 0 := by
      rintro rfl
      rw [map_zero] at hd
      omega
    rw [h1, if_neg (Ne.symm h2), sub_zero]
  · exact hH.coeff_eq_zero d hd

/-- **First step of [GGV1] Lemma "v positivos" (kernel):** for a Keller pair, `ρ + σ ≤ p + q`. -/
theorem keller_weight_ge {Pp Qq A B : MvPolynomial (Fin 2) K} {p q : ℤ} {c : K} (hc : c ≠ 0)
    (hPp : IsWeightedHomogeneous w Pp p) (hQq : IsWeightedHomogeneous w Qq q)
    (hA : WLt w A p) (hB : WLt w B q) (hJ : Jac K (Pp + A) (Qq + B) = C c) :
    w 0 + w 1 ≤ p + q := by
  obtain ⟨hH, hR⟩ := jac_top hPp hQq hA hB
  have hsum : Jac K (Pp + A) (Qq + B) =
      Jac K Pp Qq + (Jac K (Pp + A) (Qq + B) - Jac K Pp Qq) := by ring
  have h0 : (Jac K (Pp + A) (Qq + B)).coeff 0 ≠ 0 := by rw [hJ, coeff_C, if_pos rfl]; exact hc
  rw [hsum, MvPolynomial.coeff_add] at h0
  by_cases h1 : (Jac K Pp Qq).coeff 0 = 0
  · rw [h1, zero_add] at h0
    have := hR 0 h0
    rw [map_zero] at this
    omega
  · have := hH h1
    rw [map_zero] at this
    omega

/-- the hypothesis `p + q ≠ ρ + σ` of `keller_top_bracket` is load-bearing: the identity
`(x, y)` with `w = (1,1)`, `p = q = 1`, is Keller and `Jac(x,y) = 1 ≠ 0`. -/
theorem keller_top_needs_ne :
    IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ℤ)) (X 0 : MvPolynomial (Fin 2) K) 1 ∧
    IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ℤ)) (X 1 : MvPolynomial (Fin 2) K) 1 ∧
    Jac K (X 0 + 0) (X 1 + 0) = C 1 ∧ Jac K (X 0) (X 1) ≠ 0 := by
  refine ⟨isWeightedHomogeneous_X _ _ _, isWeightedHomogeneous_X _ _ _, ?_, ?_⟩
  · simp [Jac, pderiv_X]
  · simp [Jac, pderiv_X]

/-- non-vacuity of `keller_top_bracket`: `(P,Q) = (y² + x, y)` is Keller (`Jac = 1`); with
`w = (1,1)`: `Pp = y²` (degree 2), `A = x` (weight 1 < 2), `Qq = y` (degree 1), `B = 0`;
`p + q = 3 ≠ 2 = ρ + σ`, and indeed `Jac(y², y) = 0`. -/
theorem keller_top_witness :
    IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ℤ)) ((X 1) ^ 2 : MvPolynomial (Fin 2) K) 2 ∧
    WLt (fun _ : Fin 2 => (1 : ℤ)) (X 0 : MvPolynomial (Fin 2) K) 2 ∧
    IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ℤ)) (X 1 : MvPolynomial (Fin 2) K) 1 ∧
    WLt (fun _ : Fin 2 => (1 : ℤ)) (0 : MvPolynomial (Fin 2) K) 1 ∧
    Jac K (X 1 ^ 2 + X 0) (X 1 + 0) = C 1 ∧ Jac K (X 1 ^ 2) (X 1) = 0 := by
  have hX1 : IsWeightedHomogeneous (fun _ : Fin 2 => (1 : ℤ)) (X 1 : MvPolynomial (Fin 2) K) 1 :=
    isWeightedHomogeneous_X (R := K) (fun _ : Fin 2 => (1 : ℤ)) (1 : Fin 2)
  refine ⟨?_, ?_, hX1, fun d hd => by simp at hd, ?_, ?_⟩
  · have := hX1.pow 2
    simpa using this
  · intro d hd
    rw [coeff_X'] at hd
    split_ifs at hd with h
    · subst h; simp [Finsupp.weight_single]
    · exact absurd rfl hd
  · simp [Jac, pderiv_X, Derivation.leibniz_pow]
  · simp [Jac, pderiv_X, Derivation.leibniz_pow]

end W33P43
