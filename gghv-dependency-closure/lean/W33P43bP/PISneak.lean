-- W33-P43b PLANT PI (sneaked Cureton import): declared OWN; has NO direct `import Puiseux` line,
-- reaches `Puiseux.Basic` transitively through `W33P43bP.PIMid`.  Uses no Cureton constant.
-- Expected: both import-graph detectors (Lean env graph, Python source graph) report VIOLATION.
import W33P43b.Own.Puis
import W33P43bP.PIMid
theorem w33p43b_sneak : (1 : ℕ) = 1 := rfl
