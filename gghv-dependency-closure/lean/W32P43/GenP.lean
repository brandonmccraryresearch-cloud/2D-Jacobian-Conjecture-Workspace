/-
W32-P43 item 2 (GEN) and the C* link of item 1.  FRESH CODE.

* `Jac`, `Keller`, `IsAuto`, `CE` : Keller maps of the plane over a field `K`, polynomial
  automorphisms, counterexamples to JC(2) (Keller and not an automorphism).
* `GenCore K PL` (NAMED PREMISE, reading B, NOT proved) — P1 layers (i)+(ii): every counterexample
  `(P,Q)` gives an admissible complete chain `c` (condition (4) of [GGV5] Def "valid edges" given by
  `PL`) and `(m,n) ∈ MN_k(𝒜_{j+1})` with `max(deg P, deg Q) = max(m,n)·v₁₁(A₀)`.  It rests on
    (i)  [GGV1] (arXiv:1401.1784) §4–§5: Cor 5.21 / Cor "B finito" (TeX l.3058): a counterexample
         gives, after a polynomial automorphism, a minimal standard (m,n)-pair (Def 4.3); this uses
         Prop "primera condicion estandar" (l.1665), Prop 1.13/2.1 (alignment), vdE 10.2.21/10.2.23;
    (ii) [GGV5] (arXiv:1708.07936) Theorem "standard pair generates complete chain" (TeX l.942,
         proof ll.1016–1140), Prop "cond div" (l.1287: admissibility), Def "mn families" (l.1500:
         the degree equation), and for condition (4) [GGV2] (1605.09430) Remark "parte inferior"
         l.924 ← Prop "restriccion de direcciones" l.388 ← Cor "cassier nouges" l.360 ← Thm l.308
         ← Prop "Newton Puiseux" l.292 ← Prop "puiseux" l.280.
  The `m ↔ n` orientation (swap of P and Q) is inside the premise.
* `CstarLink K PL` (NAMED PREMISE, reading B, NOT proved): a counterexample whose chain key is the C*
  key `((7,21),(12≀4,5)),(2,3),84` yields a solution of the normalised truncated C* system
  `CstarSys K`.  It packages W5-P1b premises P-a (normalisation, [GGV1] Prop 1.13/2.1), P-b (chain →
  Newton polygon of P: S_P = {i−j≤2, 4i−j≤14}), P-c (S_Q ∝ S_P: i−j≤3, 4i−j≤21), P-d (truncation
  soundness, hand).
* `cstarSys_false` (kernel): `CstarSys K` has no solution in characteristic 0 (the W5-P1b
  certificate, re-built verbatim as `W32P43.W5.W5P1b_cstar_truncated_inconsistent`).
* `ce_deg_gt150_or_printed` (kernel, from the two premises): every counterexample has
  `max deg > 150` or its corner-sequence key is one of the 34 printed [GGV5] §6 rows — for ANY `PL`,
  so condition (4) is NOT used; C* enters ONLY through `CstarLink` + `cstarSys_false`.
-/
import W32P43.Final150
import W32P43.Cstar

set_option autoImplicit false

namespace W32P43
open W31P43 MvPolynomial

section Keller
variable (K : Type*) [Field K]

/-- the Jacobian determinant of `(P, Q)` in `K[x, y] = MvPolynomial (Fin 2) K` -/
noncomputable def Jac (P Q : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

/-- `(P, Q)` is a Keller map: constant nonzero Jacobian -/
def Keller (P Q : MvPolynomial (Fin 2) K) : Prop := ∃ c : K, c ≠ 0 ∧ Jac K P Q = C c

/-- `(P, Q)` is a polynomial automorphism of the plane: it has a two-sided polynomial inverse -/
def IsAuto (P Q : MvPolynomial (Fin 2) K) : Prop :=
  ∃ G H : MvPolynomial (Fin 2) K,
    bind₁ ![G, H] P = X 0 ∧ bind₁ ![G, H] Q = X 1 ∧
    bind₁ ![P, Q] G = X 0 ∧ bind₁ ![P, Q] H = X 1

/-- a counterexample to JC(2) over `K` -/
def CE (P Q : MvPolynomial (Fin 2) K) : Prop := Keller K P Q ∧ ¬ IsAuto K P Q

/-- the Jacobian is antisymmetric -/
theorem jac_swap (P Q : MvPolynomial (Fin 2) K) : Jac K Q P = - Jac K P Q := by
  unfold Jac; ring

/-- Keller is symmetric in `(P, Q)` (the `m ↔ n` swap of [GGV5] §5–§6 starts here) -/
theorem keller_swap {P Q : MvPolynomial (Fin 2) K} (h : Keller K P Q) : Keller K Q P := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨-c, neg_ne_zero.2 hc, by rw [jac_swap, h, map_neg]⟩

/-- the identity is Keller and an automorphism (non-vacuity of the definitions) -/
theorem id_keller_auto : Keller K (X 0) (X 1) ∧ IsAuto K (X 0) (X 1) := by
  refine ⟨⟨1, one_ne_zero, ?_⟩, ⟨X 0, X 1, ?_, ?_, ?_, ?_⟩⟩
  · simp [Jac, pderiv_X]
  all_goals simp

end Keller

/-! ### the C* system (W5-P1b) -/

/-- the normalised truncated C* system of W5-P1b (41 equations, 62 unknowns, exactly as in the
certificate statement; P-a normalisation substituted, μ = 1) is SOLVABLE in `K`, stated as
"not every assignment violates it" (classically the same as `∃` a solution; this binder form avoids
a 103-fold nested `∃/∧`, which made elaboration time out — W32-F lesson). -/
def CstarSys (K : Type*) [Field K] : Prop :=
  ¬ ∀ p_0_0 p_0_1 p_0_2 p_0_3 p_1_0 p_1_1 p_1_2 p_1_3 p_1_4 p_2_1 p_2_2 p_2_3 p_2_4 p_2_5 p_3_2 p_3_3 p_3_4 p_3_5 p_3_6 p_4_3 p_4_4 p_4_5 p_4_6 p_4_7 p_5_6 p_5_7 p_5_8 q_0_0 q_0_1 q_0_2 q_1_0 q_1_1 q_1_2 q_1_3 q_2_0 q_2_1 q_2_2 q_2_3 q_2_4 q_3_1 q_3_2 q_3_3 q_3_4 q_3_5 q_4_2 q_4_3 q_4_4 q_4_5 q_4_6 q_5_3 q_5_4 q_5_5 q_5_6 q_5_7 q_6_4 q_6_5 q_6_6 q_6_7 q_6_8 q_7_7 q_7_8 q_7_9 : K,
    ((-1)*p_0_1*q_1_0 + (1)*p_1_0*q_0_1 + (-1)) = 0 →
    ((-2)*p_0_1*q_2_0 + (1)*p_1_0*q_1_1 + (-1)*p_1_1*q_1_0 + (2)*q_0_1) = 0 →
    ((-2)*p_0_1*q_2_1 + (-4)*p_0_2*q_2_0 + (2)*p_1_0*q_1_2 + (-2)*p_1_2*q_1_0 + (2)*p_2_1*q_0_1 + (4)*q_0_2) = 0 →
    ((-3)*p_0_1 + (1)*p_1_0*q_2_1 + (-2)*p_1_1*q_2_0 + (-1)*p_2_1*q_1_0 + (2)*q_1_1) = 0 →
    ((-3)*p_0_1*q_3_1 + (-6)*p_0_2 + (2)*p_1_0*q_2_2 + (-1)*p_1_1*q_2_1 + (-4)*p_1_2*q_2_0 + (1)*p_2_1*q_1_1 + (-2)*p_2_2*q_1_0 + (6)*q_0_1 + (4)*q_1_2) = 0 →
    ((-3)*p_0_1*q_3_2 + (-6)*p_0_2*q_3_1 + (-9)*p_0_3 + (3)*p_1_0*q_2_3 + (-3)*p_1_2*q_2_1 + (-6)*p_1_3*q_2_0 + (3)*p_2_1*q_1_2 + (-3)*p_2_3*q_1_0 + (3)*p_3_2*q_0_1 + (12)*q_0_2 + (6)*q_1_3) = 0 →
    ((1)*p_1_0*q_3_1 + (-3)*p_1_1 + (-2)*p_2_1*q_2_0 + (-2)*q_1_0 + (2)*q_2_1) = 0 →
    ((-12)*p_0_1 + (2)*p_1_0*q_3_2 + (-2)*p_1_1*q_3_1 + (-6)*p_1_2 + (-4)*p_2_2*q_2_0 + (-2)*p_3_2*q_1_0 + (4)*q_1_1 + (4)*q_2_2) = 0 →
    ((-4)*p_0_1*q_4_2 + (-24)*p_0_2 + (3)*p_1_0*q_3_3 + (-1)*p_1_1*q_3_2 + (-5)*p_1_2*q_3_1 + (-9)*p_1_3 + (2)*p_2_1*q_2_2 + (-2)*p_2_2*q_2_1 + (-6)*p_2_3*q_2_0 + (1)*p_3_2*q_1_1 + (-3)*p_3_3*q_1_0 + (4)*q_0_1 + (10)*q_1_2 + (6)*q_2_3) = 0 →
    ((-4)*p_0_1*q_4_3 + (-8)*p_0_2*q_4_2 + (-36)*p_0_3 + (4)*p_1_0*q_3_4 + (-4)*p_1_2*q_3_2 + (-8)*p_1_3*q_3_1 + (-12)*p_1_4 + (4)*p_2_1*q_2_3 + (-4)*p_2_3*q_2_1 + (-8)*p_2_4*q_2_0 + (4)*p_3_2*q_1_2 + (-4)*p_3_4*q_1_0 + (4)*p_4_3*q_0_1 + (8)*q_0_2 + (16)*q_1_3 + (8)*q_2_4) = 0 →
    ((2)*p_1_0*q_4_2 + (-9)*p_1_1 + (-1)*p_2_1*q_3_1 + (-6)*p_2_2 + (-4)*p_3_2*q_2_0 + (-2)*q_1_0 + (2)*q_2_1 + (4)*q_3_2) = 0 →
    ((-15)*p_0_1 + (3)*p_1_0*q_4_3 + (-2)*p_1_1*q_4_2 + (-21)*p_1_2 + (1)*p_2_1*q_3_2 + (-4)*p_2_2*q_3_1 + (-9)*p_2_3 + (-1)*p_3_2*q_2_1 + (-6)*p_3_3*q_2_0 + (-3)*p_4_3*q_1_0 + (2)*q_1_1 + (8)*q_2_2 + (6)*q_3_3) = 0 →
    ((-5)*p_0_1*q_5_3 + (-30)*p_0_2 + (4)*p_1_0*q_4_4 + (-1)*p_1_1*q_4_3 + (-6)*p_1_2*q_4_2 + (-33)*p_1_3 + (3)*p_2_1*q_3_3 + (-2)*p_2_2*q_3_2 + (-7)*p_2_3*q_3_1 + (-12)*p_2_4 + (2)*p_3_2*q_2_2 + (-3)*p_3_3*q_2_1 + (-8)*p_3_4*q_2_0 + (1)*p_4_3*q_1_1 + (-4)*p_4_4*q_1_0 + (6)*q_1_2 + (14)*q_2_3 + (8)*q_3_4) = 0 →
    ((-5)*p_0_1*q_5_4 + (-10)*p_0_2*q_5_3 + (-45)*p_0_3 + (5)*p_1_0*q_4_5 + (-5)*p_1_2*q_4_3 + (-10)*p_1_3*q_4_2 + (-45)*p_1_4 + (5)*p_2_1*q_3_4 + (-5)*p_2_3*q_3_2 + (-10)*p_2_4*q_3_1 + (-15)*p_2_5 + (5)*p_3_2*q_2_3 + (-5)*p_3_4*q_2_1 + (-10)*p_3_5*q_2_0 + (5)*p_4_3*q_1_2 + (-5)*p_4_5*q_1_0 + (10)*q_1_3 + (20)*q_2_4 + (10)*q_3_5) = 0 →
    ((6)*p_1_0 + (-6)*p_2_1 + (-6)*p_3_2 + (-4)*q_2_0 + (4)*q_4_2) = 0 →
    ((3)*p_1_0*q_5_3 + (-9)*p_1_1 + (-18)*p_2_2 + (-3)*p_3_2*q_3_1 + (-9)*p_3_3 + (-6)*p_4_3*q_2_0 + (6)*q_3_2 + (6)*q_4_3) = 0 →
    ((-6)*p_0_1 + (4)*p_1_0*q_5_4 + (-2)*p_1_1*q_5_3 + (-24)*p_1_2 + (2)*p_2_1*q_4_3 + (-4)*p_2_2*q_4_2 + (-30)*p_2_3 + (-6)*p_3_3*q_3_1 + (-12)*p_3_4 + (-2)*p_4_3*q_2_1 + (-8)*p_4_4*q_2_0 + (4)*q_2_2 + (12)*q_3_3 + (8)*q_4_4) = 0 →
    ((-6)*p_0_1*q_6_4 + (-12)*p_0_2 + (5)*p_1_0*q_5_5 + (-1)*p_1_1*q_5_4 + (-7)*p_1_2*q_5_3 + (-39)*p_1_3 + (4)*p_2_1*q_4_4 + (-2)*p_2_2*q_4_3 + (-8)*p_2_3*q_4_2 + (-42)*p_2_4 + (3)*p_3_2*q_3_3 + (-3)*p_3_3*q_3_2 + (-9)*p_3_4*q_3_1 + (-15)*p_3_5 + (2)*p_4_3*q_2_2 + (-4)*p_4_4*q_2_1 + (-10)*p_4_5*q_2_0 + (8)*q_2_3 + (18)*q_3_4 + (10)*q_4_5) = 0 →
    ((-6)*p_0_1*q_6_5 + (-12)*p_0_2*q_6_4 + (-18)*p_0_3 + (6)*p_1_0*q_5_6 + (-6)*p_1_2*q_5_4 + (-12)*p_1_3*q_5_3 + (-54)*p_1_4 + (6)*p_2_1*q_4_5 + (-6)*p_2_3*q_4_3 + (-12)*p_2_4*q_4_2 + (-54)*p_2_5 + (6)*p_3_2*q_3_4 + (-6)*p_3_4*q_3_2 + (-12)*p_3_5*q_3_1 + (-18)*p_3_6 + (6)*p_4_3*q_2_3 + (-6)*p_4_5*q_2_1 + (-12)*p_4_6*q_2_0 + (-6)*p_5_6*q_1_0 + (12)*q_2_4 + (24)*q_3_5 + (12)*q_4_6) = 0 →
    ((3)*p_1_0 + (-3)*p_2_1 + (-15)*p_3_2 + (-9)*p_4_3 + (-2)*q_3_1 + (4)*q_4_2 + (6)*q_5_3) = 0 →
    ((4)*p_1_0*q_6_4 + (-3)*p_1_1 + (1)*p_2_1*q_5_3 + (-18)*p_2_2 + (-2)*p_3_2*q_4_2 + (-27)*p_3_3 + (-5)*p_4_3*q_3_1 + (-12)*p_4_4 + (2)*q_3_2 + (10)*q_4_3 + (8)*q_5_4) = 0 →
    ((5)*p_1_0*q_6_5 + (-2)*p_1_1*q_6_4 + (-9)*p_1_2 + (3)*p_2_1*q_5_4 + (-4)*p_2_2*q_5_3 + (-33)*p_2_3 + (1)*p_3_2*q_4_3 + (-6)*p_3_3*q_4_2 + (-39)*p_3_4 + (-1)*p_4_3*q_3_2 + (-8)*p_4_4*q_3_1 + (-15)*p_4_5 + (6)*q_3_3 + (16)*q_4_4 + (10)*q_5_5) = 0 →
    ((6)*p_1_0*q_6_6 + (-1)*p_1_1*q_6_5 + (-8)*p_1_2*q_6_4 + (-15)*p_1_3 + (5)*p_2_1*q_5_5 + (-2)*p_2_2*q_5_4 + (-9)*p_2_3*q_5_3 + (-48)*p_2_4 + (4)*p_3_2*q_4_4 + (-3)*p_3_3*q_4_3 + (-10)*p_3_4*q_4_2 + (-51)*p_3_5 + (3)*p_4_3*q_3_3 + (-4)*p_4_4*q_3_2 + (-11)*p_4_5*q_3_1 + (-18)*p_4_6 + (-12)*p_5_6*q_2_0 + (10)*q_3_4 + (22)*q_4_5 + (12)*q_5_6) = 0 →
    ((7)*p_1_0*q_6_7 + (-7)*p_1_2*q_6_5 + (-14)*p_1_3*q_6_4 + (-21)*p_1_4 + (7)*p_2_1*q_5_6 + (-7)*p_2_3*q_5_4 + (-14)*p_2_4*q_5_3 + (-63)*p_2_5 + (7)*p_3_2*q_4_5 + (-7)*p_3_4*q_4_3 + (-14)*p_3_5*q_4_2 + (-63)*p_3_6 + (7)*p_4_3*q_3_4 + (-7)*p_4_5*q_3_2 + (-14)*p_4_6*q_3_1 + (-21)*p_4_7 + (-7)*p_5_6*q_2_1 + (-14)*p_5_7*q_2_0 + (14)*q_3_5 + (28)*q_4_6 + (14)*q_5_7) = 0 →
    ((2)*p_2_1*q_6_4 + (-6)*p_2_2 + (-1)*p_3_2*q_5_3 + (-27)*p_3_3 + (-4)*p_4_3*q_4_2 + (-36)*p_4_4 + (4)*q_4_3 + (14)*q_5_4 + (10)*q_6_5) = 0 →
    ((4)*p_2_1*q_6_5 + (-4)*p_2_2*q_6_4 + (-12)*p_2_3 + (2)*p_3_2*q_5_4 + (-6)*p_3_3*q_5_3 + (-42)*p_3_4 + (-8)*p_4_4*q_4_2 + (-48)*p_4_5 + (-18)*p_5_6 + (8)*q_4_4 + (20)*q_5_5 + (12)*q_6_6) = 0 →
    ((7)*p_1_0*q_7_7 + (6)*p_2_1*q_6_6 + (-2)*p_2_2*q_6_5 + (-10)*p_2_3*q_6_4 + (-18)*p_2_4 + (5)*p_3_2*q_5_5 + (-3)*p_3_3*q_5_4 + (-11)*p_3_4*q_5_3 + (-57)*p_3_5 + (4)*p_4_3*q_4_4 + (-4)*p_4_4*q_4_3 + (-12)*p_4_5*q_4_2 + (-60)*p_4_6 + (-13)*p_5_6*q_3_1 + (-21)*p_5_7 + (12)*q_4_5 + (26)*q_5_6 + (14)*q_6_7) = 0 →
    ((8)*p_1_0*q_7_8 + (8)*p_2_1*q_6_7 + (-8)*p_2_3*q_6_5 + (-16)*p_2_4*q_6_4 + (-24)*p_2_5 + (8)*p_3_2*q_5_6 + (-8)*p_3_4*q_5_4 + (-16)*p_3_5*q_5_3 + (-72)*p_3_6 + (8)*p_4_3*q_4_5 + (-8)*p_4_5*q_4_3 + (-16)*p_4_6*q_4_2 + (-72)*p_4_7 + (-8)*p_5_6*q_3_2 + (-16)*p_5_7*q_3_1 + (-24)*p_5_8 + (16)*q_4_6 + (32)*q_5_7 + (16)*q_6_8) = 0 →
    ((-3)*p_3_2 + (-21)*p_4_3 + (2)*q_5_3 + (12)*q_6_4) = 0 →
    ((-9)*p_3_3 + (-3)*p_4_3*q_5_3 + (-36)*p_4_4 + (6)*q_5_4 + (18)*q_6_5) = 0 →
    ((3)*p_3_2*q_6_5 + (-6)*p_3_3*q_6_4 + (-15)*p_3_4 + (1)*p_4_3*q_5_4 + (-8)*p_4_4*q_5_3 + (-51)*p_4_5 + (-57)*p_5_6 + (10)*q_5_5 + (24)*q_6_6 + (14)*q_7_7) = 0 →
    ((7)*p_2_1*q_7_7 + (6)*p_3_2*q_6_6 + (-3)*p_3_3*q_6_5 + (-12)*p_3_4*q_6_4 + (-21)*p_3_5 + (5)*p_4_3*q_5_5 + (-4)*p_4_4*q_5_4 + (-13)*p_4_5*q_5_3 + (-66)*p_4_6 + (-14)*p_5_6*q_4_2 + (-69)*p_5_7 + (14)*q_5_6 + (30)*q_6_7 + (16)*q_7_8) = 0 →
    ((9)*p_2_1*q_7_8 + (9)*p_3_2*q_6_7 + (-9)*p_3_4*q_6_5 + (-18)*p_3_5*q_6_4 + (-27)*p_3_6 + (9)*p_4_3*q_5_6 + (-9)*p_4_5*q_5_4 + (-18)*p_4_6*q_5_3 + (-81)*p_4_7 + (-9)*p_5_6*q_4_3 + (-18)*p_5_7*q_4_2 + (-81)*p_5_8 + (18)*q_5_7 + (36)*q_6_8 + (18)*q_7_9) = 0 →
    ((-6)*p_4_3 + (4)*q_6_4) = 0 →
    ((-2)*p_4_3*q_6_4 + (-12)*p_4_4 + (8)*q_6_5) = 0 →
    ((2)*p_4_3*q_6_5 + (-8)*p_4_4*q_6_4 + (-18)*p_4_5 + (-60)*p_5_6 + (12)*q_6_6 + (28)*q_7_7) = 0 →
    ((7)*p_3_2*q_7_7 + (6)*p_4_3*q_6_6 + (-4)*p_4_4*q_6_5 + (-14)*p_4_5*q_6_4 + (-24)*p_4_6 + (-15)*p_5_6*q_5_3 + (-75)*p_5_7 + (16)*q_6_7 + (34)*q_7_8) = 0 →
    ((10)*p_3_2*q_7_8 + (10)*p_4_3*q_6_7 + (-10)*p_4_5*q_6_5 + (-20)*p_4_6*q_6_4 + (-30)*p_4_7 + (-10)*p_5_6*q_5_4 + (-20)*p_5_7*q_5_3 + (-90)*p_5_8 + (20)*q_6_8 + (40)*q_7_9) = 0 →
    ((-21)*p_5_6 + (14)*q_7_7) = 0 →
    ((7)*p_4_3*q_7_7 + (-16)*p_5_6*q_6_4 + (-27)*p_5_7 + (18)*q_7_8) = 0 →
    ((11)*p_4_3*q_7_8 + (-11)*p_5_6*q_6_5 + (-22)*p_5_7*q_6_4 + (-33)*p_5_8 + (22)*q_7_9) = 0 → False

/-- the W5-P1b certificate, as a statement about `CstarSys` -/
theorem cstarSys_false (K : Type*) [Field K] [CharZero K] : ¬ CstarSys K :=
  fun h => h (W5.W5P1b_cstar_truncated_inconsistent (K := K))

/-- the corner-sequence key of a chain and an `(m,n)` -/
def keyOf (c : Ch) (m n : ℤ) : Key := ((corners c).map geo, m, n, max m n * c.v11)

/-- **GenCore (named premise; P1 layers (i)+(ii); reading B, not proved).** -/
def GenCore (K : Type*) [Field K] (PL : ℤ → ℤ → Prop) : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) K, CE K P Q →
    ∃ (c : Ch) (k m n : ℤ), Complete PL c ∧ Adm c ∧ MNk c.fin k m n ∧
      (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11

/-- **CstarLink (named premise; W5-P1b P-a..P-d; reading B, not proved).** -/
def CstarLink (K : Type*) [Field K] (PL : ℤ → ℤ → Prop) : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) K, CE K P Q → ∀ (c : Ch) (k m n : ℤ), Complete PL c → Adm c →
    MNk c.fin k m n → (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 →
    keyOf c m n = normKey CstarKey → CstarSys K

/-- **A6: the ≤150 list, condition (4) unused, C* through the W5-P1b certificate.** Over a field of
characteristic 0, under `GenCore K PL` and `CstarLink K PL` for ANY `PL`: every counterexample has
`max(deg P, deg Q) > 150`, or it has an admissible complete chain whose corner-sequence key is one
of the 34 printed [GGV5] §6 rows. -/
theorem ce_deg_gt150_or_printed {K : Type*} [Field K] [CharZero K] {PL : ℤ → ℤ → Prop}
    (hG : GenCore K PL) (hL : CstarLink K PL) {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PL c ∧ MNk c.fin k m n ∧
        (max P.totalDegree Q.totalDegree : ℤ) = max m n * c.v11 ∧
        keyOf c m n ∈ P6.map normKey := by
  obtain ⟨c, k, m, n, hc, ha, hmn, hd⟩ := hG P Q hPQ
  by_cases h150 : 150 < max P.totalDegree Q.totalDegree
  · exact Or.inl h150
  · right
    have hle : max m n * c.v11 ≤ 150 := by omega
    refine ⟨c, k, m, n, hc, hmn, hd, gghv_le150_noCstar PL c hc ha hmn hle ?_⟩
    intro heq
    exact cstarSys_false K (hL P Q hPQ c k m n hc ha hmn hd heq)

/-- without `CstarLink` the C* key is the ONLY extra possibility (≤150, condition (4) unused). -/
theorem ce_deg_gt150_or_printed_or_cstar {K : Type*} [Field K] {PL : ℤ → ℤ → Prop}
    (hG : GenCore K PL) {P Q : MvPolynomial (Fin 2) K} (hPQ : CE K P Q) :
    150 < max P.totalDegree Q.totalDegree ∨
      ∃ (c : Ch) (k m n : ℤ), Complete PL c ∧ MNk c.fin k m n ∧
        (keyOf c m n ∈ P6.map normKey ∨
          (keyOf c m n = normKey CstarKey ∧ ∀ e ∈ c.es, e.l = 1 ∧ e.a' = 2 ∧ e.b' = 1)) := by
  obtain ⟨c, k, m, n, hc, ha, hmn, hd⟩ := hG P Q hPQ
  by_cases h150 : 150 < max P.totalDegree Q.totalDegree
  · exact Or.inl h150
  · exact Or.inr ⟨c, k, m, n, hc, hmn, gghv_le150 PL c hc ha hmn (by omega)⟩

end W32P43
