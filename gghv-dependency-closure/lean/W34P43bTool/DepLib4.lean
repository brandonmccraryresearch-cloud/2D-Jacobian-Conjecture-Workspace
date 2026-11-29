/-
W34-P43b tool v4 (= W33 DepLib3 with prefixes `W34P43b`, `W34P43bP` added to the path set and `W34P43b.Own` added to the OWN rule; VERDICT rule unchanged; additionally THM lines report TGT = which of the named premise Props `W32P43.EdgeHasRoot`, `W33P43b.Own.HeightRoot`, `W32P43.RamBound` the theorem's path-constant closure reaches — a consumer report, not part of the VERDICT).
W33-P43b tool v3 (= v2 with the W33-P43 prefix `W33P43` added to the P43-path set, so the
import/constant graph also covers W33-P43's Cota/PLLC/Bracket/NewtonPair headline theorems; OWN and
VERDICT rules unchanged).  v2 (same OWN rule and VERDICT rule as DepLib; only the constant-closure
implementation is memoized, and THM lines also report CURTHM = Cureton THEOREMS reached (excluding
`_proof_n` auxiliaries of Cureton definitions): the direct P43-path adjacency is computed ONCE per constant, then
reachability is a graph search on that small graph).  Import-graph and constant-graph detector over the COMPILED environment (oleans).
Not a reported theorem file.  For every module on the P43 path it computes the transitive import
closure from `env.header.moduleData` and lists the vendored Cureton modules (`Puiseux.*`) reached;
for every theorem declared in a P43-path module it computes the closure of used constants
restricted to P43-path modules and lists the Cureton constants reached.
OWN rule (fixed in PREREG): a module is OWN iff its name starts with `W33P43b.Own` or
`W32P43b.Own` and it is not `W32P43b.Own.Agree`, or it is in the extra list passed to `runDep`.
VERDICT VIOLATION iff an OWN module's import closure contains a `Puiseux` module, or a theorem
declared in an OWN module reaches a Cureton constant.
-/
import Lean

open Lean

namespace W34P43bTool4

def pathPrefixes : List Name := [`W34P43b, `W34P43bP, `W33P43b, `W33P43bP, `W33P43, `W32P43b, `W32P43, `W31P43, `Puiseux]

def isPath (m : Name) : Bool := pathPrefixes.any (fun p => p.isPrefixOf m)

def isCur (m : Name) : Bool := (`Puiseux).isPrefixOf m

def isOwnMod (extra : List Name) (m : Name) : Bool :=
  ((`W34P43b.Own).isPrefixOf m || (`W33P43b.Own).isPrefixOf m || (`W32P43b.Own).isPrefixOf m) && m != `W32P43b.Own.Agree
    || extra.contains m

def modOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?

def modTable (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let mut t : Std.HashMap Name (Array Name) := {}
  let ns := env.header.moduleNames
  for i in [0:ns.size] do
    t := t.insert ns[i]! (env.header.moduleData[i]!.imports.map (·.module))
  return t

def importClosure (t : Std.HashMap Name (Array Name)) (m : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut st : Array Name := #[m]
  while st.size > 0 do
    let x := st.back!
    st := st.pop
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
      for y in t.getD x #[] do
        st := st.push y
  return out

def usedConsts (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++
    match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]

/-- direct used constants of `c` that live in P43-path modules -/
def pathAdj (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some ci => (usedConsts ci).filter fun y =>
      match modOf env y with
      | some m => isPath m
      | none => false
  | none => #[]

/-- (Cureton constants reached, number of P43-path constants visited), using a shared adjacency cache -/
def targets : List Name := [`W32P43.EdgeHasRoot, `W33P43b.Own.HeightRoot, `W32P43.RamBound]

def constCurM (env : Environment) (c : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name × Nat × Array Name) := do
  let mut tg : Array Name := #[]
  let mut seen : NameSet := {}
  let mut cur : Array Name := #[]
  let mut n := 0
  let mut st : Array Name := #[c]
  while st.size > 0 do
    let x := st.back!
    st := st.pop
    if !seen.contains x then
      seen := seen.insert x
      n := n + 1
      if (modOf env x).any isCur then cur := cur.push x
      if targets.contains x then tg := tg.push x
      let adj ← match (← get)[x]? with
        | some a => pure a
        | none => do
          let a := pathAdj env x
          modify fun t => t.insert x a
          pure a
      for y in adj do st := st.push y
  return (cur, n, tg)

def runDep (extra : List Name) : CoreM Unit := do
  let env ← getEnv
  let t := modTable env
  let mut viol : Array Name := #[]
  for m in env.header.moduleNames do
    if isPath m && !isCur m then
      let cm := (importClosure t m).filter isCur
      let own := isOwnMod extra m
      IO.println s!"IMPORT {m} OWN={own} CURETON_MODS={cm.size} {(cm.toList.take 4)}"
      if own && cm.size > 0 then viol := viol.push m
  let mut nThm := 0
  let mut nCur := 0
  let mut cache : Std.HashMap Name (Array Name) := {}
  for (c, ci) in env.constants.map₁.toList do
    match ci with
    | .thmInfo _ =>
      if !c.isInternal then
        match modOf env c with
        | some m =>
          if isPath m && !isCur m then
            let ((cur, n, tg), cache') := (constCurM env c).run cache
            cache := cache'
            nThm := nThm + 1
            if cur.size > 0 then nCur := nCur + 1
            let own := isOwnMod extra m
            let curThm := cur.filter fun d =>
              (match env.find? d with | some (.thmInfo _) => true | _ => false) &&
                ((toString d).splitOn "_proof_").length == 1
            IO.println s!"THM {c} MOD={m} OWN={own} PATHCONSTS={n} CURETON={cur.size} CURTHM={curThm.size} TGT={tg.toList} {(curThm.toList.take 6)}"
            if own && cur.size > 0 then viol := viol.push c
        | none => pure ()
    | _ => pure ()
  IO.println s!"SUMMARY THEOREMS={nThm} RESTING_ON_CURETON={nCur}"
  for v in viol do
    IO.println s!"VERDICT VIOLATION {v}"
  if viol.isEmpty then IO.println "VERDICT CLEAN"
  IO.println "DEPDONE"

end W34P43bTool4
