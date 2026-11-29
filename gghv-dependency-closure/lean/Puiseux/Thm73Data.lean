/- ==================== VENDORED — Thm73Data interface (Phase 1) ====================
   Source: ~/workspace/research/tooling/phase4_campaign/leg12_puiseux/leg12_puiseux_2026-11-07.lean
   (427 lines; leg-5 lines 1–384 md5 0d75ba0ec362a1017f72527f3a549560, verified before vendoring).
   Vendored 2026-11-11 into `Puiseux/Thm73Data.lean`, uncommitted working file
   (no filing/pushes until G2 validation per the standing gate).
   CHANGES vs source (only these — see `Puiseux/README.md`):
   (1) §5.1 interface repair: `PiRoot.hlam : 0 < lam` → `0 ≤ lam`, and
       `f9_minor_roots` now carry `lam = 0` (was dummy `1`). Without this,
       no `Thm73Data` with nonempty `minor` exists (kernel-proved by the
       Phase 0 probe `b0_probe_minor_empty`); with it, the leg-5 proofs
       re-verify unchanged (they use `hlam_minor` to zero minor terms).
       The §5.2 (2,14) D-value question is NOT changed here — it is a
       follow-up deciding check, not part of this repair.
   (2) Doc notes recording the repair (PiRoot doc, §8 appendix header).
   The b0 probe theorems are diagnostics in `probes/` and are NOT carried
   over into this file.
   Grades: `leg5_*` CONDITIONAL on `Thm73Data`; instance values KERNEL;
   `leg12_no_thm73data_f9` KERNEL (via the discard). `link_84` stays
   CONDITIONAL (on B0) throughout this adaptation.
   -/

/- ==================== Leg 5 — [GGV6] Theorem 7.3 ====================
   CLAIM: [GGV6] Thm 7.3 is proved CONDITIONAL on a named data structure
     `Thm73Data` carrying exactly the [GGV6] §7 inputs (resultant identity,
     final-root partition, minor λ^Q = 0, degree constancy on fibres, and
     the (Inter 1)/(Inter 2) identities). The two halves of the theorem are
     kernel-proved from that data (`leg5_thm73_of_data`), and the max=84
     discard follows from it for any F9 data (`leg5_discard84_of_data`).
     Two §7 steps are THEMSELVES kernel-proved at the polynomial level:
     the resultant product formula (`leg5_resultant_eq_prod_eval_monic`)
     and the resultant multiplicativity degree split
     (`leg5_resultant_mul_deg`), plus the Jacobian-derivative lemma whose
     proof is EMPTY in the [GGV6] TeX (`leg5_jac_deriv_identity`,
     `leg5_jac_deriv_nonzero`).
   STATUS: CONDITIONAL (not unconditional). The unconditional theorem is
     BLOCKED on the π-root existence theory: Newton–Puiseux factorisation,
     the final-root partition of R(P), and the degree (valuation) of Q(α)
     for α a Puiseux root. "Puiseux" does not occur in Mathlib 4.34.0
     (grep over the overlay Mathlib source, probe1 log), so that theory
     cannot be built on this toolchain. The carried premises are named
     in `Thm73Data`, not hidden.

   CLAIM REGISTRATION (HLRE v5.1 Track F):
   - Target: `leg5_thm73_of_data` (Thm 7.3 from `Thm73Data`) and
     `leg5_discard84_of_data` (max=84 discard from F9 data).
   - Source: [GGV6] = Guccione et al., arXiv:1708.09367 (TeX
     ~/workspace/research/guccione-papers/tex/1708.09367/main.tex),
     §7 "Two formulas for the Intersection number" (TeX 407–1420):
       * Thm "Interseccion con raices mayores" (l.994): I_M = I(P,Q).
       * Thm "numero de interseccion con raices menores" (l.1343):
         I_m ≤ I(P,Q), with (Inter 1) and (Inter 2).
       * Lemma "derivada del jacobiano" (l.1332): proof EMPTY in TeX.
       * Lemma "lema auxiliar" (l.1223): items (1)–(6).
   - [X] identified from the [GGV6] bibliography (main.tex l.1580–1584):
     Xu, Yansong, "Intersection Numbers and the Jacobian Conjecture",
     arXiv:1604.07683v2. [X] Thm 5.1 = major formula, [X] Thm 4.7 =
     minor formula (equality). [GGV6] proves only the minor INEQUALITY,
     from its own (Inter 1)/(Inter 2) — it does NOT invoke [X] Thm 4.7
     as a premise. The [X] text is NOT on file in the workspace
     (tex/ holds 1310.8249, 1401.1784, 1406.0886, 1605.09430,
     1708.07936, 1708.09367 only); its Thm 4.7/5.1 statements are
     therefore NOT used as premises here and NOT quoted.
   - Correspondence (paper ↔ Lean):
       I_M = Σ_{τ∈P_M} |D_τ^P| λ_τ^Q  ↔  `IM_of` on the major list
       I_m = 1 − Σ_{τ∈P_m} (δ_τ+1)   ↔  `Im_of` on the minor list
       I(P,Q) = deg_x Res_y(P,Q)      ↔  `D.IPQ`
       Thm 7.3 (both halves)          ↔  `ggv6_thm73_stmt` (copied
       verbatim from the base, d1 lines 4583–4605) and proved from data
       by `leg5_thm73_of_data`.
   - Form choice: n/a — formalisation leg, not a literature review.
   - Grades: `leg5_major_eq_of_data`, `leg5_minor_ineq_of_data`,
     `leg5_thm73_of_data`, `leg5_discard84_of_data` CONDITIONAL on
     `Thm73Data`; `leg5_jac_deriv_identity/nonzero/factors_ne`,
     `leg5_resultant_eq_prod_eval_monic`, `leg5_resultant_mul_deg`,
     the F9 instance values KERNEL (axiom lists in the axioms run).
   - Published-number alignment UNVERIFIED (as in the base): the
     published [GGV6] numbering of Thm 7.3 vs the arXiv numbering is
     not checked here; the arXiv theorems above are the source.

   PREMISE LEDGER (one row per carried premise; all live in `Thm73Data`):
   | # | Premise | Where it enters | Status |
   |---|---|---|---|
   | P1 | Resultant identity: IPQ = Σ_{α∈roots} degQ α, i.e.
         deg_x Res_y(P,Q) = Σ_α deg_x Q(α) over the Puiseux roots
         of P. Polynomial half KERNEL (`leg5_resultant_eq_prod_eval_monic`:
         Res = ∏ Q(α) over roots in an algebraically closed field);
         the degree/valuation half (deg_x on Puiseux roots, and the
         P_ξ generic-ξ identification) CARRIED. | `hIPQ` | CARRIED
         (polynomial half KERNEL) |
   | P2 | Final-root partition: the Puiseux roots of P are the
         disjoint union of the fibres D_τ^P over the final major and
         minor π-roots, with |D_τ^P| = τ.D (Newton–Puiseux + Props
         6.4/6.6 + Prop "raiz final de una raiz"). | `hdisj`,
         `hunion`, `hcard` | CARRIED — no Puiseux theory in Mathlib |
   | P3 | Degree constancy on fibres: deg_x Q(α) = λ_τ^Q for
         α ∈ D_τ^P (Lemma "Q en alpha es Q en tau"), and λ_τ^Q = 0
         for τ minor (Prop "raices menores y raices mayores" (1)a). |
         `hdeg`, `hlam_minor` | CARRIED |
   | P4 | (Inter 1): I(P,P_y·Q) = deg(P) − Σ_{τ∈P_m} |D_τ^P|(1+δ_τ),
         from Lemma "derivada del jacobiano" (proof EMPTY in TeX;
         algebraic core KERNEL here: `leg5_jac_deriv_identity`) +
         Lemma "lema auxiliar" (2),(4). | `hInter1` | CARRIED
         (Jacobian-derivative core KERNEL) |
   | P5 | (Inter 2): I(P,P_y) ≤ deg(P) − 1 − Σ_{τ∈P_m}
         (|D_τ^P|−1)(δ_τ+1), from Lemma "lema auxiliar" (3),(5),(6)
         + I(P_y,Q_y) = 0 (Jacobian condition, Res = 1). |
         `hInter2` | CARRIED |
   | P6 | Resultant multiplicativity split: I(P,P_y·Q) =
         I(P,P_y) + I(P,Q). Degree half KERNEL at the polynomial
         level (`leg5_resultant_mul_deg`); the identification of
         these natDegrees with the paper's I(·,·) CARRIED. |
         `hsplit` | CARRIED (polynomial half KERNEL) |

   WHAT THIS DISCHARGES: nothing unconditional. It moves the assembly's
   `link_84` field one level down: from "conditional on the bare Thm 7.3
   statement" (`ggv6_discard84_from_thm73`) to "conditional on the named
   §7 data `Thm73Data` for the F9 family" (`leg5_discard84_of_data`),
   with the §7 argument itself kernel-proved from that data and two of
   its steps kernel-proved at the polynomial level. The remaining gap is
   exactly P1–P6 above, i.e. the π-root existence theory.
   -/

import Mathlib

open Polynomial

/- ==================== §0. Base copies (verbatim, d1 4583–4650) ==================== -/

/-- A π-root τ of a Keller pair, as used in [GGV6] §6–§7: D_τ is
    |D_τ^P| (the number of roots of P associated to τ), λ_τ is the
    major weight λ_τ^Q, δ_τ is the minor weight.
    NOTE: this copy adds `deriving DecidableEq` (the base pin has no
    deriving clause); the structure and its fields are unchanged. The
    instance is needed for `List.toFinset` / `Finset ∪` below.
    PHASE 1 REPAIR (§5.1): `hlam` is `0 ≤ lam` (was `0 < lam`): the
    old bound made `Thm73Data` with nonempty `minor` impossible
    (`hlam_minor` demands `τ.lam = 0`), kernel-proved by the Phase 0
    probe `b0_probe_minor_empty`. Minor roots now carry `lam = 0`
    (their true λ^Q); major roots keep `lam = 1/7 > 0`. -/
structure PiRoot where
  D : ℕ
  lam : ℚ
  delta : ℚ
  hD : 0 < D
  hlam : 0 ≤ lam
deriving DecidableEq

/-- I_M = Σ over major π-roots of D_τ · λ_τ ([GGV6] l.995). -/
def IM_of (roots : List PiRoot) : ℚ :=
  (roots.map (fun τ => (τ.D : ℚ) * τ.lam)).sum

/-- I_m = 1 − Σ over minor π-roots of (δ_τ + 1) ([GGV6] l.1344). -/
def Im_of (roots : List PiRoot) : ℚ :=
  1 - (roots.map (fun τ => τ.delta + 1)).sum

/-- [GGV6] Theorem 7.3 — STATEMENT PINNED, CARRIED (base). The major
    equality I_M = I(P,Q) and the minor inequality I_m ≤ I(P,Q). -/
def ggv6_thm73_stmt (rootsM rootsm : List PiRoot) (IPQ : ℚ) : Prop :=
  IM_of rootsM = IPQ ∧ Im_of rootsm ≤ IPQ

/-- The F₉ family at j = 0 (the (7,21) row, GGHV §3): 7 major
    π-roots with D = 4, λ = 1/7 (so D·λ = 4/7 each). -/
def f9_major_roots : List PiRoot :=
  List.replicate 7 ⟨4, 1 / 7, 0, by norm_num, by norm_num⟩

/-- The F₉ family at j = 0: 8 minor π-roots, one with δ = −3 and
    seven with δ = −9/7 (so δ + 1 = −2 and −2/7). -/
def f9_minor_roots : List PiRoot :=
  ⟨1, 0, -3, by norm_num, by norm_num⟩ ::
    List.replicate 7 ⟨1, 0, -9 / 7, by norm_num, by norm_num⟩

/-- [GGV6] F₉ instance, major sum (PROVED): I_M = 7·(4·(1/7)) = 4. -/
theorem ggv6_instance_84_IM : IM_of f9_major_roots = 4 := by
  simp [IM_of, f9_major_roots]
  norm_num

/-- [GGV6] F₉ instance, minor sum (PROVED): I_m =
    1 − ((−3+1) + 7·(−9/7+1)) = 1 − (−2 − 2) = 5. -/
theorem ggv6_instance_84_Im : Im_of f9_minor_roots = 5 := by
  simp [Im_of, f9_minor_roots]
  norm_num

/- ==================== §1. List ↔ Finset bridges for IM_of / Im_of ==================== -/

/-- `IM_of` as a Finset sum over the nodup list's `toFinset`. -/
theorem IM_of_eq_sum_toFinset (l : List PiRoot) (hl : l.Nodup) :
    IM_of l = ∑ τ ∈ l.toFinset, (τ.D : ℚ) * τ.lam := by
  have aux : ∀ l : List PiRoot, l.Nodup →
      (l.map (fun τ => (τ.D : ℚ) * τ.lam)).sum
        = ∑ τ ∈ l.toFinset, (τ.D : ℚ) * τ.lam := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      obtain ⟨ha, hl⟩ := hl
      rw [List.map_cons, List.sum_cons, ih hl, List.toFinset_cons,
        Finset.sum_insert (by simpa using ha)]
  exact aux l hl

/-- `Im_of` as a Finset sum over the nodup list's `toFinset`. -/
theorem Im_of_eq_sum_toFinset (l : List PiRoot) (hl : l.Nodup) :
    Im_of l = 1 - ∑ τ ∈ l.toFinset, (τ.delta + 1) := by
  have aux : ∀ l : List PiRoot, l.Nodup →
      (l.map (fun τ => τ.delta + 1)).sum
        = ∑ τ ∈ l.toFinset, (τ.delta + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      obtain ⟨ha, hl⟩ := hl
      rw [List.map_cons, List.sum_cons, ih hl, List.toFinset_cons,
        Finset.sum_insert (by simpa using ha)]
  unfold Im_of
  rw [aux l hl]

/-- `IM_of` on a Finset's `toList`, as a Finset sum. -/
theorem IM_of_toList (s : Finset PiRoot) :
    IM_of s.toList = ∑ τ ∈ s, (τ.D : ℚ) * τ.lam := by
  rw [IM_of_eq_sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

/-- `Im_of` on a Finset's `toList`, as a Finset sum. -/
theorem Im_of_toList (s : Finset PiRoot) :
    Im_of s.toList = 1 - ∑ τ ∈ s, (τ.delta + 1) := by
  rw [Im_of_eq_sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

/- ==================== §2. The §7 input data ==================== -/

/-- The [GGV6] §7 input data for Theorem 7.3, over an abstract type `α`
    of Puiseux roots of P. Every field is one named §7 step; see the
    premise ledger in the file header (P1–P6). `degQ α` is deg_x Q(α);
    `fibre τ` is D_τ^P; `IPPyQ`/`IPPy` are I(P,P_y·Q)/I(P,P_y).
    The `[DecidableEq α]` binder is a formality (any type carries it
    noncomputably via `Classical.decEq`); it is needed only for the
    `Finset` operations in the fields. -/
structure Thm73Data (α : Type*) [DecidableEq α] where
  IPQ : ℚ
  degP : ℚ
  IPPyQ : ℚ
  IPPy : ℚ
  major : Finset PiRoot
  minor : Finset PiRoot
  roots : Finset α
  fibre : PiRoot → Finset α
  degQ : α → ℚ
  hMajMin : Disjoint major minor
  hdisj : ∀ i ∈ major ∪ minor, ∀ j ∈ major ∪ minor, i ≠ j →
    Disjoint (fibre i) (fibre j)
  hunion : (major ∪ minor).biUnion fibre = roots
  hcard : ∀ τ ∈ major ∪ minor, (fibre τ).card = τ.D
  hdeg : ∀ τ ∈ major ∪ minor, ∀ a ∈ fibre τ, degQ a = τ.lam
  hlam_minor : ∀ τ ∈ minor, τ.lam = 0
  hIPQ : IPQ = ∑ a ∈ roots, degQ a
  hInter1 : IPPyQ = degP - ∑ τ ∈ minor, ((fibre τ).card : ℚ) * (τ.delta + 1)
  hInter2 : IPPy ≤ degP - 1 - ∑ τ ∈ minor, (((fibre τ).card : ℚ) - 1) * (τ.delta + 1)
  hsplit : IPPyQ = IPPy + IPQ

/- ==================== §3. Major equality from the data ==================== -/

/-- Major equality ([GGV6] Thm "Interseccion con raices mayores",
    l.994) from the §7 data: the resultant identity (P1) + the
    final-root partition (P2) + degree constancy on fibres and
    λ^Q = 0 on minor roots (P3) give I_M = I(P,Q).
    Proof: Σ_α degQ α = Σ_{τ major} Σ_{α∈D_τ} λ_τ + Σ_{τ minor} 0
    = Σ_{τ major} |D_τ|·λ_τ = I_M. -/
theorem leg5_major_eq_of_data {α : Type*} [DecidableEq α] (D : Thm73Data α) :
    IM_of D.major.toList = D.IPQ := by
  rw [IM_of_toList]
  have hsum : ∑ a ∈ D.roots, D.degQ a
      = ∑ τ ∈ D.major, (τ.D : ℚ) * τ.lam := by
    rw [← D.hunion, Finset.sum_biUnion D.hdisj, Finset.sum_union D.hMajMin]
    have hmin : ∑ τ ∈ D.minor, ∑ a ∈ D.fibre τ, D.degQ a = 0 := by
      apply Finset.sum_eq_zero
      intro τ hτ
      apply Finset.sum_eq_zero
      intro a ha
      rw [D.hdeg τ (Finset.mem_union_right _ hτ) a ha, D.hlam_minor τ hτ]
    rw [hmin, add_zero]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [Finset.sum_congr rfl
      (fun a ha => D.hdeg τ (Finset.mem_union_left _ hτ) a ha),
      Finset.sum_const, nsmul_eq_mul,
      D.hcard τ (Finset.mem_union_left _ hτ)]
  rw [D.hIPQ]
  exact hsum.symm

/- ==================== §4. Minor inequality from the data ==================== -/

/-- Minor inequality ([GGV6] Thm "numero de interseccion con raices
    menores", l.1343) from the §7 data: (Inter 1) (P4) and (Inter 2)
    (P5) with the resultant split (P6) give
    I(P,Q) = I(P,P_y·Q) − I(P,P_y)
           ≥ (degP − Σ|D|(1+δ)) − (degP − 1 − Σ(|D|−1)(1+δ))
           = 1 − Σ(1+δ) = I_m. -/
theorem leg5_minor_ineq_of_data {α : Type*} [DecidableEq α] (D : Thm73Data α) :
    Im_of D.minor.toList ≤ D.IPQ := by
  rw [Im_of_toList]
  have hkey : ∑ τ ∈ D.minor, ((D.fibre τ).card : ℚ) * (τ.delta + 1)
      - ∑ τ ∈ D.minor, (((D.fibre τ).card : ℚ) - 1) * (τ.delta + 1)
      = ∑ τ ∈ D.minor, (τ.delta + 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ hτ
    ring
  have hIPQeq : D.IPQ = D.IPPyQ - D.IPPy := by linarith [D.hsplit]
  rw [hIPQeq]
  linarith [D.hInter1, D.hInter2, hkey]

/- ==================== §5. Assembly: Thm 7.3 + max=84 discard ==================== -/

/-- [GGV6] Theorem 7.3 from the §7 data: the pinned statement
    `ggv6_thm73_stmt` (major equality + minor inequality). -/
theorem leg5_thm73_of_data {α : Type*} [DecidableEq α] (D : Thm73Data α) :
    ggv6_thm73_stmt D.major.toList D.minor.toList D.IPQ :=
  ⟨leg5_major_eq_of_data D, leg5_minor_ineq_of_data D⟩

/-- The GGHV §3 max=84 discard from F9 data: for any §7 data whose
    major/minor lists are the F9 lists, I_M = 4 and I_m = 5 contradict
    I_m ≤ I(P,Q) = I_M. This is the exact form the assembly's `link_84`
    field needs; it replaces the bare-statement conditional
    `ggv6_discard84_from_thm73` by a conditional on the named §7 data. -/
theorem leg5_discard84_of_data {α : Type*} [DecidableEq α] (D : Thm73Data α)
    (hmaj : D.major.toList = f9_major_roots)
    (hmin : D.minor.toList = f9_minor_roots) : False := by
  obtain ⟨h1, h2⟩ := leg5_thm73_of_data D
  rw [hmaj, ggv6_instance_84_IM] at h1
  rw [hmin, ggv6_instance_84_Im] at h2
  rw [← h1] at h2
  norm_num at h2

/- ==================== §6. Jacobian-derivative lemma ====================
   [GGV6] Lemma "derivada del jacobiano" (TeX l.1332): for any
   α ∈ K((x^{-1/l})), Q_y(α)·dP(α)/dx − P_y(α)·dQ(α)/dx ∈ K×.
   The TeX proof is EMPTY (`\begin{proof} \end{proof}`). The algebraic
   core is proved here: with dP(α)/dx = P_x(α) + P_y(α)·α' and
   dQ(α)/dx = Q_x(α) + Q_y(α)·α', the chain-rule identity
   Q_y·dP − P_y·dQ = P_x·Q_y − P_y·Q_x = [P,Q] = 1 holds for ANY
   α' — no characteristic hypothesis, no Puiseux theory needed.
   Since P(α) = 0 identically in x, dP(α)/dx = 0, so
   −P_y(α)·dQ(α)/dx = 1, i.e. P_y(α)·dQ(α)/dx = −1 ∈ K×, which is
   exactly the form the (Inter 1) proof uses. -/

/-- Chain-rule identity behind Lemma "derivada del jacobiano":
    Q_y·(P_x + P_y·α') − P_y·(Q_x + Q_y·α') = [P,Q]. -/
theorem leg5_jac_deriv_identity {K : Type*} [Field K] {Px Py Qx Qy ap : K}
    (hJac : Px * Qy - Py * Qx = 1) :
    Qy * (Px + Py * ap) - Py * (Qx + Qy * ap) = 1 := by
  linear_combination hJac

/-- Lemma "derivada del jacobiano", algebraic core: with dP(α)/dx = 0
    (P(α) = 0) and [P,Q] = 1, P_y(α)·dQ(α)/dx = −1. -/
theorem leg5_jac_deriv_nonzero {K : Type*} [Field K] {Px Py Qx Qy ap : K}
    (hP : Px + Py * ap = 0) (hJac : Px * Qy - Py * Qx = 1) :
    Py * (Qx + Qy * ap) = -1 := by
  have h : Qy * (Px + Py * ap) - Py * (Qx + Qy * ap) = 1 :=
    leg5_jac_deriv_identity hJac
  rw [hP] at h
  linear_combination -h

/-- Consequence used in the (Inter 1) proof: both factors are nonzero,
    so P_y(α)·dQ(α)/dx ∈ K×. -/
theorem leg5_jac_deriv_factors_ne {K : Type*} [Field K] {Px Py Qx Qy ap : K}
    (hP : Px + Py * ap = 0) (hJac : Px * Qy - Py * Qx = 1) :
    Py ≠ 0 ∧ (Qx + Qy * ap) ≠ 0 := by
  have h := leg5_jac_deriv_nonzero hP hJac
  constructor
  · intro hPy
    rw [hPy, zero_mul] at h
    exact absurd h (by simp)
  · intro hdQ
    rw [hdQ, mul_zero] at h
    exact absurd h (by simp)

/- ==================== §7. Resultant identities (polynomial level) ====================
   These are the polynomial-level halves of premises P1 and P6.
   `resultant_eq_prod_eval` and `resultant_mul_right` are Mathlib
   (`Mathlib/RingTheory/Polynomial/Resultant/Basic.lean`); the paper's
   Res_y is over R = K[x] and the roots live in the algebraic closure
   of K(x), so the field-level statements below are applied after base
   change — the base change and the deg_x valuation are part of the
   carried content of P1/P6, not claimed here. -/

/-- Resultant product formula, monic case (the "resultant computation"
    for the major equality, at the polynomial level): if P is monic and
    splits over a field F, Res(P,Q) = ∏_{α root of P} Q(α). -/
theorem leg5_resultant_eq_prod_eval_monic {F : Type*} [Field F] {P Q : F[X]}
    (hP : P.Monic) (hPs : P.Splits) :
    Polynomial.resultant P Q = (P.roots.map Q.eval).prod := by
  have h := Polynomial.resultant_eq_prod_eval P Q Q.natDegree le_rfl hPs
  rw [hP.leadingCoeff, one_pow, one_mul] at h
  exact h

/-- Resultant multiplicativity, degree form (the split behind
    I(P,P_y·Q) = I(P,P_y) + I(P,Q), at the polynomial level):
    natDegree Res(P, Q₁·Q₂) = natDegree Res(P,Q₁) + natDegree Res(P,Q₂).
    Stated over `K[X][X]`: P, Q₁, Q₂ are polynomials in y with
    coefficients in K[x], so their resultant lies in K[x] and its
    natDegree is deg_x — the paper's I(·,·). -/
theorem leg5_resultant_mul_deg {K : Type*} [Field K] {P Q₁ Q₂ : K[X][X]}
    (hQ1 : Q₁ ≠ 0) (hQ2 : Q₂ ≠ 0)
    (h1 : Polynomial.resultant P Q₁ ≠ 0) (h2 : Polynomial.resultant P Q₂ ≠ 0) :
    (Polynomial.resultant P (Q₁ * Q₂)).natDegree
      = (Polynomial.resultant P Q₁).natDegree
        + (Polynomial.resultant P Q₂).natDegree := by
  have h := Polynomial.resultant_mul_right P Q₁ Q₂ P.natDegree le_rfl
  rw [Polynomial.natDegree_mul hQ1 hQ2, h, Polynomial.natDegree_mul h1 h2]

/- ==================== §8. Leg 12 appendix (NEW, 2026-11-07) ====================
   Lines 1–384 above are leg 5's file as vendored into this Puiseux tree
   WITH the §5.1 interface repair only (`hlam : 0 ≤ lam`; minor `lam := 0`).
   Source leg-5 md5 (pre-repair, lines 1–384): 0d75ba0ec362a1017f72527f3a549560;
   source whole-file md5: 43c282e70dacee736276e528668bee5b.
   This section is the only new content of leg 12. It does NOT prove Thm 7.3 unconditionally; it proves,
   by kernel, that the most tempting shortcut to it is impossible.

   THE COMBINATORIAL-FIAT ROUTE AND WHY IT FAILS. `Thm73Data` is an abstract
   data structure: its type `α` of Puiseux roots is arbitrary, and its fields
   are numerical identities. A tempting route (b') is to build a `Thm73Data`
   for the F9 lists "by fiat" — take `α = Fin 36`, lay out fibres of the
   stated cardinalities, set `degQ` to the stated λ values, and choose
   `IPQ, degP, IPPyQ, IPPy` to satisfy the remaining fields — without ever
   exhibiting a Keller pair or a Puiseux root. If that were possible,
   `leg5_discard84_of_data` would then prove `False` unconditionally and
   Lean would be inconsistent. It is impossible, and the reason is pure
   arithmetic in the F9 numbers, visible in the fields themselves:
     * hInter1: IPPyQ = degP − Σ_{τ minor} |D_τ|(1+δ_τ) = degP − (−2 − 2)
       = degP + 4 (one minor root has D=1, δ=−3, so (1)(−2) = −2; seven
       have D=1, δ=−9/7, so 7·(−2/7) = −2).
     * hIPQ + major data: IPQ = Σ_α degQ α = 7·4·(1/7) + 8·1·0 = 4.
     * hsplit: IPPyQ = IPPy + IPQ, so IPPy = (degP + 4) − 4 = degP.
     * hInter2: IPPy ≤ degP − 1 − Σ_{τ minor} (|D_τ|−1)(δ_τ+1) = degP − 1,
       since every minor root has |D_τ| = 1 and the sum is 0.
     Hence degP ≤ degP − 1: contradiction. The `Thm73Data` fields are
     JOINTLY UNSATISFIABLE for the F9 lists. That is exactly as it must be:
     the §7 argument shows that IF (P,Q) is a Keller pair in the F9 family
     THEN such data exists; since the data cannot exist, no such pair exists
     — the discard. The data can therefore only be discharged by the genuine
     existence proof for a general pair (the π-root existence theory, i.e.
     Newton–Puiseux), never by fiat. The theorem below is that
     unsatisfiability, proved by kernel from `leg5_discard84_of_data`. -/

/-- No §7 data exists for the F9 lists (any root type `α`): the
    `Thm73Data` fields are jointly unsatisfiable for
    `f9_major_roots` / `f9_minor_roots`. Hence the combinatorial-fiat
    route to unconditional Thm 7.3 is impossible; `Thm73Data` for F9
    can only come from the genuine π-root existence theory. -/
theorem leg12_no_thm73data_f9 {α : Type*} [DecidableEq α] :
    ¬ ∃ D : Thm73Data α,
      D.major.toList = f9_major_roots ∧ D.minor.toList = f9_minor_roots := by
  rintro ⟨D, hmaj, hmin⟩
  exact leg5_discard84_of_data D hmaj hmin
