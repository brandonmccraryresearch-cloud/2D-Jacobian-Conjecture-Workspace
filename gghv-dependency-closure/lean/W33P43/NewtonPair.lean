/-
W33-P43 item 5 — decide-free Newton facts for the plant design (F-508 fix).  FRESH CODE.

W32-P43's Newton plants PB/PB2/PB3 used `decide +kernel` on `Finset ℚ` facts; a false instance
failed with "did not reduce", never "is false", so the pre-registered detector could not fire.
Here the same three facts are proved WITHOUT `decide`: the two-point lemma `isSlope_pair` turns
`IsSlope {p,r} γ` into the rational equation `lin γ p = lin γ r`, closed by `norm_num`/`linarith`.
The data are ℕ-exponents and integer valuations.  The plants (lean/W33P43P/PB1..PB3) are these
three proofs with ONLY the value `1/2` replaced by the false value `1`.
-/
import W32P43.Newton

set_option autoImplicit false

namespace W33P43
open W32P43

/-- **two-point face lemma (kernel)**: for two distinct points, `γ` is a slope iff the two linear
forms agree. -/
theorem isSlope_pair {p r : ℕ × ℚ} (h : p ≠ r) (γ : ℚ) :
    Newton.IsSlope {p, r} γ ↔ Newton.lin γ p = Newton.lin γ r := by
  have hsub : Newton.face {p, r} γ ⊆ {p, r} := fun x hx => (Newton.mem_face.1 hx).1
  unfold Newton.IsSlope
  constructor
  · intro hc
    have heq : Newton.face {p, r} γ = {p, r} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h]; exact hc)
    have hp : p ∈ Newton.face {p, r} γ := by rw [heq]; exact Finset.mem_insert_self _ _
    have hr : r ∈ Newton.face {p, r} γ := by rw [heq]; simp
    have h1 := (Newton.mem_face.1 hp).2 r (by simp)
    have h2 := (Newton.mem_face.1 hr).2 p (by simp)
    exact le_antisymm h1 h2
  · intro he
    have heq : Newton.face {p, r} γ = {p, r} := by
      refine Finset.Subset.antisymm hsub (fun x hx => Newton.mem_face.2 ⟨hx, ?_⟩)
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
    rw [heq, Finset.card_pair h]

theorem pts_ne : ((0, 1) : ℕ × ℚ) ≠ (2, 0) := by simp [Prod.ext_iff]

/-- true twin of plant PB1: the face of `{(0,1),(2,0)}` at `γ = 1/2` has two points -/
theorem tb1 : Newton.IsSlope ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) (1 / 2) := by
  rw [isSlope_pair pts_ne]; simp only [Newton.lin]; norm_num

/-- true twin of plant PB2: `1/2 ∈ slopes {(0,1),(2,0)}` -/
theorem tb2 : (1 / 2 : ℚ) ∈ Newton.slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) := by
  rw [Newton.mem_slopes, isSlope_pair pts_ne]; simp only [Newton.lin]; norm_num

/-- true twin of plant PB3: `slopes {(0,1),(2,0)} = {1/2}` -/
theorem tb3 : Newton.slopes ({(0, 1), (2, 0)} : Finset (ℕ × ℚ)) = {1 / 2} := by
  ext γ
  rw [Newton.mem_slopes, isSlope_pair pts_ne, Finset.mem_singleton]
  simp only [Newton.lin]; push_cast
  constructor <;> intro h <;> linarith

end W33P43
