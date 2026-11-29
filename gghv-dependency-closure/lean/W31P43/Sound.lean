/-
W31-P43 Phase A, file 4: soundness of the generator — every chain satisfying the printed
definitions (any condition-(4) predicate `PL`) is produced by `allChains tTrue M`.
FRESH CODE.
-/
import W31P43.Gen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace W31P43

/-! ### directions -/

theorem coprime_param {ρ σ w u : ℤ} (hg : Int.gcd ρ σ = 1) (hwu : Int.gcd w u = 1)
    (h : ρ * w + σ * u = 0) : (ρ = -u ∧ σ = w) ∨ (ρ = u ∧ σ = -w) := by
  have h1 : u ∣ ρ * w := ⟨-σ, by linear_combination h⟩
  have h2 : ρ ∣ u * σ := ⟨-w, by linear_combination h⟩
  have h3 : w ∣ σ * u := ⟨-ρ, by linear_combination h⟩
  have h4 : σ ∣ w * ρ := ⟨-u, by linear_combination h⟩
  have hwu' : Int.gcd u w = 1 := by rw [Int.gcd_comm]; exact hwu
  have hg' : Int.gcd σ ρ = 1 := by rw [Int.gcd_comm]; exact hg
  have d1 : u ∣ ρ := Int.dvd_of_dvd_mul_left_of_gcd_one h1 hwu'
  have d2 : ρ ∣ u := Int.dvd_of_dvd_mul_left_of_gcd_one h2 hg
  have d3 : w ∣ σ := Int.dvd_of_dvd_mul_left_of_gcd_one h3 hwu
  have d4 : σ ∣ w := Int.dvd_of_dvd_mul_left_of_gcd_one h4 hg'
  have e1 := Int.natAbs_eq_of_dvd_dvd d2 d1
  have e2 := Int.natAbs_eq_of_dvd_dvd d4 d3
  rcases Int.natAbs_eq_natAbs_iff.mp e1 with r1 | r1 <;>
  rcases Int.natAbs_eq_natAbs_iff.mp e2 with r2 | r2 <;> rw [r1, r2] at h ⊢
  · have : u * w = 0 := by linarith
    rcases mul_eq_zero.mp this with z | z
    · left; constructor <;> omega
    · right; constructor <;> omega
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · have : u * w = 0 := by linarith
    rcases mul_eq_zero.mp this with z | z
    · right; constructor <;> omega
    · left; constructor <;> omega

/-- normal form of `dirP` -/
theorem dirP_nf {l r s : ℤ} (hnz : r ≠ 0 ∨ l * s ≠ 0) :
    ∃ g w u : ℤ, 0 < g ∧ Int.gcd w u = 1 ∧ r = w * g ∧ l * s = u * g ∧
      dirP l r s = (if w * g - u * g > 0 then (-u, w) else (u, -w)) := by
  have H : 0 < Int.gcd r (l * s) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    omega
  obtain ⟨w, u, hwu, hr, hX⟩ := Int.exists_gcd_one H
  have hd : (0 : ℤ) < (Int.gcd r (l * s) : ℤ) := by exact_mod_cast H
  refine ⟨(Int.gcd r (l * s) : ℤ), w, u, hd, hwu, hr, hX, ?_⟩
  have hg0 : (Int.gcd r (l * s) : ℤ) ≠ 0 := ne_of_gt hd
  show (if r - l * s > 0 then (-(l * s) / (Int.gcd r (l * s) : ℤ), r / (Int.gcd r (l * s) : ℤ))
      else (l * s / (Int.gcd r (l * s) : ℤ), -r / (Int.gcd r (l * s) : ℤ))) = _
  generalize (Int.gcd r (l * s) : ℤ) = g at hr hX hg0 ⊢
  generalize l * s = X at hr hX ⊢
  subst hr; subst hX
  rw [← neg_mul, ← neg_mul, Int.mul_ediv_cancel _ hg0, Int.mul_ediv_cancel _ hg0,
    Int.mul_ediv_cancel _ hg0, Int.mul_ediv_cancel _ hg0]

theorem dirP_spec {l r s : ℤ} (hnz : r ≠ 0 ∨ l * s ≠ 0) :
    Int.gcd (dirP l r s).1 (dirP l r s).2 = 1 ∧
      (dirP l r s).1 * r + (dirP l r s).2 * (l * s) = 0 := by
  obtain ⟨g, w, u, -, hwu, hr, hX, hd⟩ := dirP_nf hnz
  rw [hd, hr, hX]
  split_ifs
  · refine ⟨?_, by ring⟩
    show Int.gcd (-u) w = 1
    rw [Int.gcd_comm, Int.gcd_neg]; exact hwu
  · refine ⟨?_, by ring⟩
    show Int.gcd u (-w) = 1
    rw [Int.gcd_neg, Int.gcd_comm]; exact hwu

theorem dirP_unique {l r s ρ σ : ℤ} (hnz : r ≠ 0 ∨ l * s ≠ 0) (hg : Int.gcd ρ σ = 1)
    (hp : 0 < ρ + σ) (hv : ρ * r + σ * (l * s) = 0) : dirP l r s = (ρ, σ) := by
  obtain ⟨g, w, u, hgp, hwu, hr, hX, hd⟩ := dirP_nf hnz
  rw [hd]
  have h1 : (ρ * w + σ * u) * g = 0 := by rw [hr, hX] at hv; linear_combination hv
  have h2 : ρ * w + σ * u = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · omega
  rcases coprime_param hg hwu h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at hp ⊢
    split_ifs with hc
    · rfl
    · exfalso
      have : 0 < (w - u) * g := mul_pos (by linarith) hgp
      apply hc; linarith
  · rw [e1, e2] at hp ⊢
    split_ifs with hc
    · exfalso
      have : 0 < (u - w) * g := mul_pos (by linarith) hgp
      linarith
    · rfl

/-! ### valid edges are candidates -/

namespace Ed

theorem a_eq (e : Ed) : e.a = e.ab * e.d := (Int.ediv_mul_cancel (Int.gcd_dvd_left e.a e.b)).symm
theorem b_eq (e : Ed) : e.b = e.bb * e.d := (Int.ediv_mul_cancel (Int.gcd_dvd_right e.a e.b)).symm

theorem dir_nz {e : Ed} (h1 : 1 ≤ e.l) (h : e.a ≠ e.a' ∨ e.b ≠ e.b') :
    e.a - e.a' ≠ 0 ∨ e.l * (e.b - e.b') ≠ 0 := by
  rcases h with h | h
  · left; omega
  · right; exact mul_ne_zero (by omega) (by omega)

/-- the geometric facts of a valid edge: `b' < b`, `a' ≤ a`, and the direction annihilates. -/
theorem valid_geom {PL : ℤ → ℤ → Prop} {e : Ed} (hv : e.Valid PL) :
    e.b' < e.b ∧ e.ρ * (e.a - e.a') + e.σ * (e.l * (e.b - e.b')) = 0 ∧
      Int.gcd e.ρ e.σ = 1 ∧ 1 ≤ e.b := by
  obtain ⟨hl, ha, hb, ha', hb', hne, hI, -, hlt, h2, -, -⟩ := hv
  obtain ⟨hgcd, hann⟩ := dirP_spec (dir_nz hl hne)
  have hann' : e.ρ * (e.a - e.a') + e.σ * (e.l * (e.b - e.b')) = 0 := hann
  obtain ⟨hρ, hσ, hρσ⟩ := hI
  have hρ' : 0 < e.ρ := hρ
  have hρσ' : 0 < e.ρ + e.σ := hρσ
  refine ⟨?_, hann', hgcd, ?_⟩
  · by_contra hc
    push Not at hc
    have t0 : e.l * (e.b - e.b') ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have t1 : e.ρ * (e.a - e.a') < e.ρ * (e.l * (e.b - e.b')) :=
      Int.mul_lt_mul_of_pos_left (by linarith) hρ'
    have t2 : (e.ρ + e.σ) * (e.l * (e.b - e.b')) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) t0
    linarith
  · by_contra hc
    push Not at hc
    have : e.l * e.b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega

theorem mem_cands {PL : ℤ → ℤ → Prop} {e : Ed} (hv : e.Valid PL) {μ : ℤ} (hμ : e.Mu3 μ) :
    (μ, e) ∈ cands e.l e.a e.b := by
  obtain ⟨hbb, hann, hgcd, hb1⟩ := valid_geom hv
  obtain ⟨hl, ha, hb, ha', hb', hne, hI, -, hlt, h2, -, -⟩ := hv
  have hμb := mu3_bound hμ
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hμ
  obtain ⟨hρ, hσ, hρσ⟩ := hI
  -- the direction of ℱ − (1,1) is e.dir
  have hnz : μ * e.ab - e.l ≠ 0 ∨ e.l * (μ * e.bb - 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    have c2' : μ * e.bb = 1 := by
      rcases mul_eq_zero.mp c2 with z | z
      · omega
      · omega
    have c1' : μ * e.ab = e.l := by omega
    have key : μ * (e.l * e.b - e.a) = 0 := by
      linear_combination (μ * e.l) * e.b_eq - μ * e.a_eq + (e.l * e.d) * c2' - e.d * c1'
    rcases mul_eq_zero.mp key with z | z
    · omega
    · omega
  have hp : dirP e.l (μ * e.ab - e.l) (μ * e.bb - 1) = (e.ρ, e.σ) :=
    dirP_unique hnz hgcd hρσ (by linear_combination m7)
  unfold cands
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨μ, hμb, e.b', mem_irange.mpr ⟨hb', by omega⟩, ?_⟩
  show (if ((dirP e.l (μ * e.ab - e.l) (μ * e.bb - 1)).2 * e.l * (e.b - e.b')) %
        (dirP e.l (μ * e.ab - e.l) (μ * e.bb - 1)).1 = 0 then
      some (μ, (⟨e.l, e.a, e.b, e.a + (dirP e.l (μ * e.ab - e.l) (μ * e.bb - 1)).2 * e.l * (e.b - e.b') /
        (dirP e.l (μ * e.ab - e.l) (μ * e.bb - 1)).1, e.b'⟩ : Ed)) else none) = some (μ, e)
  rw [hp]
  have hq : e.σ * e.l * (e.b - e.b') = e.ρ * (e.a' - e.a) := by linear_combination hann
  have hρ0 : e.ρ ≠ 0 := by
    have : 0 < e.ρ := hρ
    omega
  rw [hq, Int.mul_emod_right, if_pos rfl, Int.mul_ediv_cancel_left _ hρ0]
  cases e
  simp

end Ed

theorem valid_true {PL : ℤ → ℤ → Prop} {e : Ed} {μ : ℤ} (h : e.ValidM PL μ) :
    e.ValidM (PLof tTrue) μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun _ _ => rfl⟩

theorem mem_edgesFrom {PL : ℤ → ℤ → Prop} {e : Ed} (h : e.Valid PL) :
    e ∈ edgesFrom tTrue e.l e.a e.b := by
  obtain ⟨μ, hμ⟩ := h.2.2.2.2.2.2.2.2.2.2.1
  unfold edgesFrom
  rw [List.mem_map]
  refine ⟨(μ, e), ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨Ed.mem_cands h hμ, decide_eq_true (valid_true (Ed.validM_of h hμ))⟩

theorem gen_le {e : Ed} {A : Cn} (h : e.Gen A) :
    1 ≤ A.a ∧ 1 ≤ A.b ∧ ((A = ⟨e.a', e.l, e.b'⟩ ∧ e.a' < e.l * e.b') ∨
      (e.a' > e.l * e.b' ∧ A.b ≤ e.b - 1 ∧ A = ⟨e.aγ A.b, e.l1, A.b⟩)) := by
  obtain ⟨h1, h2, h | ⟨h3, γ, h4, -, rfl⟩⟩ := h
  · exact ⟨h1, h2, Or.inl h⟩
  · refine ⟨h1, h2, Or.inr ⟨h3, ?_, rfl⟩⟩
    have hg : e.gmax ≤ e.b - 1 := min_le_right _ _
    show γ ≤ e.b - 1
    rcases h4 with ⟨-, h⟩ | ⟨-, -, h⟩ <;> omega

theorem mem_genFrom {e : Ed} {A : Cn} (h : e.Gen A) : A ∈ genFrom e := by
  obtain ⟨h1, h2, ⟨rfl, h3⟩ | ⟨h3, γ, h4, h5, rfl⟩⟩ := h
  · unfold genFrom; rw [if_pos h3, if_pos ⟨h1, h2⟩]; simp
  · have hg : e.gmax ≤ e.b - 1 := min_le_right _ _
    have hγ : γ ≤ e.b - 1 := by rcases h4 with ⟨-, h⟩ | ⟨-, -, h⟩ <;> omega
    unfold genFrom
    rw [if_neg (by omega), if_pos h3]
    simp only [List.mem_filterMap]
    refine ⟨γ, mem_irange.mpr ⟨h2, hγ⟩, ?_⟩
    have hc : (if decide e.Simple = true then γ = e.gmax else (e.b' ≤ γ ∧ γ ≤ e.gmax)) := by
      by_cases hs : e.Simple
      · rw [if_pos (decide_eq_true hs)]
        rcases h4 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd hs h
      · rw [if_neg (by simpa using hs)]
        rcases h4 with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hs
        · exact h
    rw [if_pos ⟨hc, h5, h1⟩]

theorem mem_children {PL : ℤ → ℤ → Prop} {e e1 : Ed} (h : Child PL e e1) :
    e1 ∈ children tTrue e := by
  obtain ⟨hv, hd, hg⟩ := h
  unfold children
  rw [List.mem_flatMap]
  refine ⟨⟨e1.a, e1.l, e1.b⟩, mem_genFrom hg, ?_⟩
  rw [List.mem_filter]
  exact ⟨mem_edgesFrom hv, decide_eq_true hd⟩

theorem child_b_lt {PL : ℤ → ℤ → Prop} {e e1 : Ed} (hv : e.Valid PL) (h : Child PL e e1) :
    e1.b < e.b := by
  obtain ⟨-, -, hg⟩ := h
  have hb := (Ed.valid_geom hv).1
  obtain ⟨-, -, ⟨h5, -⟩ | ⟨-, h4, -⟩⟩ := gen_le hg
  · have : e1.b = e.b' := congrArg Cn.b h5
    omega
  · exact lt_of_le_of_lt h4 (by omega)

theorem chained_fin {PL : ℤ → ℤ → Prop} :
    ∀ (es : List Ed) (F : Cn), Chained PL es F → 1 ≤ F.a ∧ 1 ≤ F.b
  | [], _, h => h.elim
  | [_], _, h => ⟨h.1, h.2.1⟩
  | _ :: e1 :: rest, F, h => chained_fin (e1 :: rest) F h.2

theorem mem_chainsFrom {PL : ℤ → ℤ → Prop} (F : Cn) (hF : Final F) :
    ∀ (rest : List Ed) (e : Ed) (f : ℕ), Chained PL (e :: rest) F →
      (∀ x ∈ e :: rest, x.Valid PL) → e.b.toNat < f →
      (⟨e :: rest, F⟩ : Ch) ∈ chainsFrom tTrue f e := by
  intro rest
  induction rest with
  | nil =>
    intro e f hc _ hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold chainsFrom
    rw [List.mem_append]
    left
    rw [List.mem_map]
    refine ⟨F, ?_, rfl⟩
    unfold finals
    rw [List.mem_filter]
    exact ⟨mem_genFrom hc, decide_eq_true hF⟩
  | cons e1 rest ih =>
    intro e f hc hv hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hve : e.Valid PL := hv e (by simp)
    have hlt := child_b_lt hve hc.1
    have hb1 := (Ed.valid_geom (hv e1 (by simp))).2.2.2
    unfold chainsFrom
    rw [List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨e1, mem_children hc.1, ?_⟩
    rw [List.mem_map]
    refine ⟨⟨e1 :: rest, F⟩, ih e1 f' hc.2 (fun x hx => hv x (by simp_all)) (by omega), rfl⟩

instance (c : Ch) : Decidable (Adm c) := by unfold Adm; infer_instance

theorem admW_of_adm {c : Ch} (h : Adm c) : AdmW c :=
  fun h' hh i hi hhi => ⟨(h h' hh i hi hhi).1, (h h' hh i hi hhi).2.1⟩

/-- **Soundness**: every admissible complete chain (for ANY condition-(4) predicate `PL`) with
`v₁₁(A₀) ≤ M` is produced by the generator run with condition (4) deleted. -/
theorem mem_allChains {PL : ℤ → ℤ → Prop} {c : Ch} (hc : Complete PL c) (ha : Adm c) {M : ℤ}
    (hM : c.v11 ≤ M) : c ∈ allChains tTrue M := by
  obtain ⟨hv, hch, hF, e0, he0, hl0⟩ := hc
  obtain ⟨es, F⟩ := c
  cases es with
  | nil => simp at he0
  | cons e rest =>
    simp only [List.head?_cons, Option.some.injEq] at he0
    subst he0
    have hve : e.Valid PL := hv e (by simp)
    obtain ⟨-, ha1, -, -, -, -, -, -, hlt, -⟩ := (show e.Valid PL from hve)
    have hv11 : e.a + e.b ≤ M := hM
    rw [hl0] at hlt
    unfold allChains
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true (admW_of_adm ha)⟩
    simp only [List.mem_flatMap]
    refine ⟨e.a, mem_irange.mpr ⟨ha1, by omega⟩, e.b, mem_irange.mpr ⟨by omega, by omega⟩, e, ?_, ?_⟩
    · have := mem_edgesFrom hve
      rw [hl0] at this
      exact this
    · exact mem_chainsFrom F hF rest e _ hch hv (by omega)

/-- rows: every `(m,n) ∈ MN_k(final)` within the degree bound appears in `tab`. -/
theorem row_mem {c : Ch} {Dmax : ℤ} {tab : List Row} (hok : rowsOK Dmax tab c = true)
    (hF : 1 ≤ c.fin.a ∧ 1 ≤ c.fin.b) (hv : 0 < c.v11) {k m n : ℤ} (hmn : MNk c.fin k m n)
    (hd : max m n * c.v11 ≤ Dmax) : (c.a0, c.b0, m, n, max m n * c.v11) ∈ tab := by
  obtain ⟨k1, k2, k3, m1, n1, mn, heq⟩ := hmn
  unfold rowsOK at hok
  rw [List.all_eq_true] at hok
  have hk : k ∈ irange 1 (c.fin.l * c.fin.b) := by
    refine mem_irange.mpr ⟨k1, ?_⟩
    have : k ≤ k * c.fin.b := by nlinarith
    linarith
  have hok2 := hok k hk
  rw [List.all_eq_true] at hok2
  have hm : m ∈ irange 2 (Dmax / c.v11) := by
    refine mem_irange.mpr ⟨by omega, Int.le_ediv_of_mul_le hv ?_⟩
    have : m * c.v11 ≤ max m n * c.v11 := Int.mul_le_mul_of_nonneg_right (le_max_left m n) hv.le
    linarith
  have h3 := hok2 m hm
  have hden : 0 < c.fin.b * c.fin.l - c.fin.a - c.fin.b * k := by linarith
  have hn : k * (m * c.fin.b - 1) / (c.fin.b * c.fin.l - c.fin.a - c.fin.b * k) = n := by
    have : k * (m * c.fin.b - 1) = n * (c.fin.b * c.fin.l - c.fin.a - c.fin.b * k) := by
      linear_combination heq
    rw [this, Int.mul_ediv_cancel _ (ne_of_gt hden)]
  rw [hn] at h3
  have hP : MNk c.fin k m n ∧ max m n * c.v11 ≤ Dmax := ⟨⟨k1, k2, k3, m1, n1, mn, heq⟩, hd⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h3
  rcases h3 with h3 | h3
  · exact absurd hP h3
  · exact List.mem_of_elem_eq_true h3

end W31P43
