/-
W33-P43 item 2 (second half) — Algorithm PLLC and Prop "cota".  FRESH CODE.

* `pllc_sound` (kernel): every output point `(a,b)` of the transcribed [GGV5] Algorithm PLLC
  (`W32P43.pllc`, any `x_max`) satisfies `0 ≤ b < a` and `b ≤ (a−b−1)²` — the algorithm only ever
  emits points inside the Prop "cota" region.
* `cota_of_pllcComplete` (kernel): `PLLCAlgComplete PL → Cota PL`.  So `PLLCAlgComplete` is the
  STRONGER premise; the ≤150 route of `W33P43.prop43_le150` needs neither (it uses `cota_abs`).
-/
import W33P43.Cota

set_option autoImplicit false

namespace W33P43
open W31P43 W32P43

theorem mem_irange {lo hi x : ℤ} (h : x ∈ irange lo hi) : lo ≤ x ∧ x ≤ hi := by
  unfold irange at h
  rw [List.mem_map] at h
  obtain ⟨k, hk, rfl⟩ := h
  rw [List.mem_range] at hk
  have : (k : ℤ) < hi - lo + 1 := Int.lt_toNat.mp hk
  omega

theorem foldl_inv {α γ : Type} (S : γ → Prop) (f : List γ → α → List γ) :
    ∀ (l : List α) (init : List γ), (∀ x ∈ init, S x) →
      (∀ q y, y ∈ l → (∀ x ∈ q, S x) → ∀ x ∈ f q y, S x) → ∀ x ∈ l.foldl f init, S x
  | [], init, hi, _ => by simpa using hi
  | y :: l, init, hi, hf => by
    rw [List.foldl_cons]
    exact foldl_inv S f l (f init y) (hf init y (List.mem_cons_self ..) hi)
      (fun q y' hy' hq => hf q y' (List.mem_cons_of_mem _ hy') hq)

theorem pllcStep_mem {pfl : List (ℤ × ℤ × (ℤ × ℤ))} {a b : ℤ} {x : ℤ × ℤ × (ℤ × ℤ)}
    (hx : x ∈ pllcStep pfl a b) : x ∈ pfl ∨ (x.1 = a ∧ x.2.1 = b) := by
  unfold pllcStep at hx
  by_cases h0 : b = 0
  · rw [if_pos h0, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, h0.symm⟩
  · rw [if_neg h0] at hx
    by_cases h2 : a > 2 * b
    · rw [if_pos h2, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr ⟨rfl, rfl⟩
    · rw [if_neg h2] at hx
      dsimp only at hx
      split_ifs at hx
      · rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hx

/-- the Prop "cota" region -/
def CotaReg (a b : ℤ) : Prop := 0 ≤ b ∧ b < a ∧ b ≤ (a - b - 1) ^ 2

theorem pfl_sound (xmax : ℤ) : ∀ x ∈ pfl xmax, CotaReg x.1 x.2.1 := by
  unfold pfl
  refine foldl_inv (fun x : ℤ × ℤ × (ℤ × ℤ) => CotaReg x.1 x.2.1) _ _ [] (by simp) ?_
  intro p a ha hp
  refine foldl_inv (fun x : ℤ × ℤ × (ℤ × ℤ) => CotaReg x.1 x.2.1) _ _ p hp ?_
  intro q b hb hq x hx
  obtain ⟨hb0, hb1⟩ := mem_irange hb
  by_cases hg : b ≤ (a - b - 1) ^ 2
  · rw [if_pos hg] at hx
    rcases pllcStep_mem hx with h | ⟨h1, h2⟩
    · exact hq x h
    · rw [h1, h2]; exact ⟨hb0, by omega, hg⟩
  · rw [if_neg hg] at hx
    exact hq x hx

/-- **PLLC soundness (kernel):** the algorithm's output lies in the Prop "cota" region. -/
theorem pllc_sound (xmax a b : ℤ) (h : (a, b) ∈ pllc xmax) : CotaReg a b := by
  unfold pllc at h
  rw [List.mem_map] at h
  obtain ⟨x, hx, hxe⟩ := h
  have := pfl_sound xmax x hx
  simp only [Prod.mk.injEq] at hxe
  rw [← hxe.1, ← hxe.2]; exact this

/-- `PLLCAlgComplete PL` (for a `PL` supported in `a ≥ 1`, as every PLLC is: Remark "los B_is
crecen") implies `Cota PL` — so it is the stronger premise. -/
theorem cota_of_pllcComplete {PL : ℤ → ℤ → Prop} (h : PLLCAlgComplete PL)
    (hpos : ∀ a b, PL a b → 1 ≤ a) : Cota PL := fun a b hab =>
  (pllc_sound a a b (h a b (hpos a b hab) hab)).2

end W33P43
