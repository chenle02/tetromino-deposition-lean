/-
Collect the project constants used by a list of theorem statements.
The first argument is a module importing all theorems, the remaining
arguments are the fully qualified names. Output includes the declarations
needed by definitions and the constructor types of inductives. Declaration
ranges are line numbers in the source of each defining module.
-/
import Lean
open Lean

def isProj (m : Name) : Bool :=
  (`TetrominoDeposition).isPrefixOf m

def projMod? (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  let m := env.header.moduleNames[i.toNat]!
  if isProj m then some m else none

unsafe def main (args : List String) : IO UInt32 := do
  let (modName :: thms) := args | throw <| IO.userError "usage: CopySpans <module> <theorem>..."
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := modName.toName }] {} (loadExts := true)
  let mut work : Array Name := #[]
  for s in thms do
    let some ci := env.find? s.toName | throw <| IO.userError s!"unknown declaration {s}"
    work := work ++ ci.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut reach : Array (Name × Name) := #[]
  while h : work.size > 0 do
    let c := work.back
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some m := projMod? env c | continue
    let some cc := env.find? c | throw <| IO.userError s!"Missing declaration {c}"
    reach := reach.push (c, m)
    work := work ++ cc.type.getUsedConstants
    match cc with
    | .defnInfo v => work := work ++ v.value.getUsedConstants
    | .thmInfo v => work := work ++ v.value.getUsedConstants
    | .opaqueInfo v => work := work ++ v.value.getUsedConstants
    | .inductInfo v => work := work ++ v.ctors.toArray
    | _ => pure ()
  let ctx : Core.Context := { fileName := "<CopySpans>", fileMap := default }
  let st : Core.State := { env }
  let span (n : Name) : IO String := do
    let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx st
    return match r with
      | some r => s!"{r.range.pos.line}\t{r.range.endPos.line}"
      | none => "-\t-"
  let active := reach.foldl (fun (s : NameSet) p => s.insert p.2) {}
  for (c, m) in reach.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"REACH\t{c}\t{m}\t{← span c}"
  for mi in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[mi]!
    unless active.contains m do continue
    for n in env.header.moduleData[mi]!.constNames do
      let s ← span n
      unless s.startsWith "-" do IO.println s!"ALL\t{n}\t{m}\t{s}"
  return 0
