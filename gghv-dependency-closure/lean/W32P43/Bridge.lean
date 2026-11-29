/-
W32-P43 REUSE-track bridge (Brandon 2026-11-28 21:00 CST: "Reuse Cureton with attribution").
This file contains NO copied Cureton code; it IMPORTS the vendored Puiseux Phase 1 tree
(gghv-dependency-closure/lean/Puiseux/, Copyright (c) 2026 Dean Cureton, released under the
Apache 2.0 license, see Puiseux/LICENSE) and combines its root theorem with our own (OWN-track)
Newton-polygon lemma `W32P43.Newton.hahn_root_isSlope`.

Result: every monic `p` over `K((t))` of positive degree (K alg. closed, char 0) has a Puiseux root
whose order is either that of the zero root or a Newton slope of `p` (Hahn-series valuation).
Theorems resting on Cureton code: `cureton_root_slope` only.
-/
import Puiseux
import W32P43.Newton

namespace W32P43.Bridge
open Polynomial W32P43.Newton

variable {K : Type*} [Field K]

/-- Cureton's Puiseux root (reuse) + our Newton slope lemma (own): the root's order is a slope. -/
theorem cureton_root_slope [IsAlgClosed K] [CharZero K] (n : ℕ+)
    {p : Polynomial (LaurentSeries K)} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    ∃ x ∈ PuiseuxSeries.subfield K, (p.map (LaurentSeries.toHahn K n)).eval x = 0 ∧
      (x = 0 ∨ IsSlope (npts (HahnSeries.addVal ℚ K) (p.map (LaurentSeries.toHahn K n))) x.order) := by
  obtain ⟨x, hx, hr⟩ := PuiseuxSeries.exists_root_mem_subfield (K := K) n hp hdeg
  refine ⟨x, hx, hr, ?_⟩
  by_cases h0 : x = 0
  · exact Or.inl h0
  · exact Or.inr (hahn_root_isSlope (hp.map _).ne_zero h0 hr)

end W32P43.Bridge
