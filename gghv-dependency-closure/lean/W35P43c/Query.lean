/-
W35-P43c — consumer query (S-333) on the COMPILED graph: every constant whose root namespace starts
with "W" (campaign modules) and whose TYPE or VALUE mentions a target constant.  Read-only metaprogram;
it states no theorem.  Imports: every W31–W35 Prop 4.3 module on the leg's LEAN_PATH that
can reach `GenCore`/`Central26`, plus this leg's own modules.
-/
import W34P43.Central
import W34P43.Bridge
import W34P43.Mult
import W34P43.Paper
import W33P43.PLLC
import W33P43.NewtonPair
import W33P43.Bracket
import W33P43.Cota
import W35P43.CZ
import W35P43.Close
import W35P43.Cons
import W35P43.Counter
import W35P43.Edge
import W35P43.Step
import W35P43.Gap
import W35P43c.Red

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let tgts : List Name := [`W34P43.Central26, `W32P43.GenCore, `W34P43.PLpaper, `W33P43.GenCoreLL,
    `W35P43c.MainEq, `W35P43c.JosephData, `W35P43c.Central26pos, `W35P43c.PLbp, `W34P43.Wit]
  let mut nW : Nat := 0
  for (n, _) in env.constants.toList do
    if n.getRoot.toString.startsWith "W" then nW := nW + 1
  logInfo m!"CAMPAIGN_CONSTANTS {nW}"
  for t in tgts do
    logInfo m!"TARGET {t} present={env.contains t}"
    for (n, ci) in env.constants.toList do
      if n.getRoot.toString.startsWith "W" && n != t then
        let inTy := ci.type.getUsedConstants.contains t
        let inVal := match ci.value? with
          | some v => v.getUsedConstants.contains t
          | none => false
        if inTy || inVal then
          logInfo m!"USE {t} <- {n} type={inTy} value={inVal}"
