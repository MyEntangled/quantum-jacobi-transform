import Jacobi

/-!
# The dependency graph of the blueprint, computed from the Lean proofs

This file reads `blueprint/deps/nodes.tsv`, which `uses.py extract` writes from the blueprint. Each line holds the label
of a node, its kind (`definition` or `result`) and its Lean declarations. For each node, the program collects the
nodes that its Lean statement and its Lean proof use. A node uses another node if one of its declarations refers to a
declaration of the other node, directly or through declarations of the library `Jacobi` that belong to no node.
The type of a definition counts as its statement together with its value. The result is `blueprint/deps/deps.tsv`.
It also writes `blueprint/deps/ranges.tsv` with the module and the lines of each declaration.

Run it from the root of the project with `lake env lean blueprint/deps/Deps.lean`.
-/

open Lean

namespace BlueprintDeps

/-- Is the constant `c` defined in a module of the library `Jacobi`? -/
def isOurs (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => (env.allImportedModuleNames[i.toNat]!).getRoot == `Jacobi
  | none => false

/-- The constants in the type and in the value of a declaration, and the constructors of an inductive type -/
def usedConsts (ci : ConstantInfo) (type value : Bool) : Array Name := Id.run do
  let mut r : Array Name := #[]
  if type then r := r ++ ci.type.getUsedConstants
  if value then
    if let some v := ci.value? (allowOpaque := true) then r := r ++ v.getUsedConstants
    if let .inductInfo ii := ci then r := r ++ ii.ctors.toArray
  return r

/-- The nodes that the constant `c` uses, directly or through constants of `Jacobi` that belong to no node -/
partial def reach (env : Environment) (nodeOf : Std.HashMap Name String) (c : Name) :
    StateM (Std.HashMap Name (Array String)) (Array String) := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c #[])
  let mut acc : Array String := #[]
  if let some ci := env.find? c then
    for d in usedConsts ci true true do
      if d == c then continue
      if let some l := nodeOf[d]? then
        unless acc.contains l do acc := acc.push l
      else if isOurs env d then
        for l in (← reach env nodeOf d) do
          unless acc.contains l do acc := acc.push l
  modify (·.insert c acc)
  return acc

/-- The nodes other than `self` that the constants `cs` use -/
def usesOf (env : Environment) (nodeOf : Std.HashMap Name String) (self : String) (cs : Array Name) :
    StateM (Std.HashMap Name (Array String)) (Array String) := do
  let mut acc : Array String := #[]
  for d in cs do
    let ls ← match nodeOf[d]? with
      | some l => pure #[l]
      | none => if isOurs env d then reach env nodeOf d else pure #[]
    for l in ls do
      unless l == self || acc.contains l do acc := acc.push l
  return acc

end BlueprintDeps

open BlueprintDeps in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let text ← IO.FS.readFile "blueprint/deps/nodes.tsv"
  let rows := (text.splitOn "\n").filter (· ≠ "") |>.map (·.splitOn "\t")
  let mut nodeOf : Std.HashMap Name String := {}
  for row in rows do
    for d in (row[2]!.splitOn ",") do
      let n := d.toName
      if (env.find? n).isNone then throwError "unknown declaration {n} in the node {row[0]!}"
      nodeOf := nodeOf.insert n row[0]!
  let mut memo : Std.HashMap Name (Array String) := {}
  let mut out := ""
  let mut ranges := ""
  for row in rows do
    let label := row[0]!
    let isDef := row[1]! == "definition"
    let mut stmt : Array Name := #[]
    let mut prf : Array Name := #[]
    for d in (row[2]!.splitOn ",") do
      let n := d.toName
      let ci := (env.find? n).get!
      match ci with
      | .thmInfo _ =>
        stmt := stmt ++ usedConsts ci true false
        prf := prf ++ usedConsts ci false true
      | _ => stmt := stmt ++ usedConsts ci true true
      let mod := match env.getModuleIdxFor? n with
        | some i => (env.allImportedModuleNames[i.toNat]!).toString
        | none => ""
      let r ← findDeclarationRanges? n
      let (l1, l2) := match r with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0, 0)
      ranges := ranges ++ s!"{n}\t{mod}\t{l1}\t{l2}\n"
    let (s, memo') := (usesOf env nodeOf label stmt).run memo
    let (p, memo'') := (usesOf env nodeOf label prf).run memo'
    memo := memo''
    let p := p.filter (fun l => !s.contains l)
    let _ := isDef
    out := out ++ s!"{label}\t{",".intercalate s.toList}\t{",".intercalate p.toList}\n"
  IO.FS.writeFile "blueprint/deps/deps.tsv" out
  IO.FS.writeFile "blueprint/deps/ranges.tsv" ranges
  logInfo m!"{rows.length} nodes"
