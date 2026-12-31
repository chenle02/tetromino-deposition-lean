/-
Read the compiled challenge and the original library side by side.
Run `lake env lean --run scripts/comparator/CheckFidelity.lean` after building
Challenge and Solution. This command does not load Solution. The two sides
deliberately use the same theorem names.
-/
import Lean

open Lean

namespace Fidelity

def project : Name := `TetrominoDeposition
def copied : Name := `TetrominoDepositionDefs
def audit : Name := `TetrominoDepositionAudit

def original (n : Name) : Name := n.replacePrefix copied project

def auxiliary (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- Compare proof auxiliaries by their propositions. The elaborator numbers
them afresh when source fragments share a module. The marker is used only
in this structural comparison, never as a proof term. -/
partial def normalize (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ t => some (normalize env t)
    | .const n us =>
      if auxiliary n then
        match env.find? n with
        | some (.thmInfo t) =>
          some (mkApp (mkConst `_fidelityAuxProof)
            (normalize env (t.type.instantiateLevelParams t.levelParams us)))
        | _ => some (.const (original n) us)
      else if copied.isPrefixOf n then some (.const (original n) us) else none
    | .proj n i t =>
      if copied.isPrefixOf n then some (.proj (original n) i (normalize env t)) else none
    | _ => none

/-- Report the first differing subexpression, including the structure name
and the index for projections. No unfolding or reduction occurs here. -/
partial def difference (x y : Expr) : String :=
  match x, y with
  | .app f a, .app g b => if f == g then difference a b else difference f g
  | .lam _ t b _, .lam _ u c _
  | .forallE _ t b _, .forallE _ u c _ =>
    if t == u then difference b c else difference t u
  | .letE _ t v b _, .letE _ u w c _ =>
    if t != u then difference t u else if v != w then difference v w else difference b c
  | .proj n i e, .proj m j f =>
    if n == m && i == j then difference e f else s!"{n}.{i} versus {m}.{j}"
  | _, _ => s!"{(toString x).take 180} versus {(toString y).take 180}"

def get (env : Environment) (name : Name) : IO ConstantInfo := do
  let some c := env.find? name | throw <| IO.userError s!"Missing declaration {name}"
  return c

def check (env : Environment) (c o : ConstantInfo) : IO Unit := do
  let failAt := fun (field : String) => IO.userError s!"MISMATCH {c.name} ({field})"
  unless c.levelParams.length == o.levelParams.length do throw (failAt "universe count")
  let us := c.levelParams.map mkLevelParam
  let equal := fun (field : String) (x y : Expr) => do
    let a := normalize env x
    let b := normalize env (y.instantiateLevelParams o.levelParams us)
    unless a == b do
      throw <| IO.userError s!"{failAt field} {difference a b}"
  equal "type" c.type o.type
  match c, o with
  | .defnInfo a, .defnInfo b => equal "value" a.value b.value
  | .opaqueInfo a, .opaqueInfo b => equal "value" a.value b.value
  | .thmInfo _, .thmInfo _ => pure ()
  | .inductInfo a, .inductInfo b =>
    unless a.ctors.map original == b.ctors && a.all.map original == b.all &&
        a.numParams == b.numParams && a.numIndices == b.numIndices &&
        a.isRec == b.isRec && a.numNested == b.numNested && a.isReflexive == b.isReflexive do
      throw (failAt "inductive type")
  | .ctorInfo a, .ctorInfo b =>
    unless original a.induct == b.induct && a.cidx == b.cidx &&
        a.numParams == b.numParams && a.numFields == b.numFields do
      throw (failAt "constructor")
  | .recInfo a, .recInfo b =>
    unless a.all.map original == b.all && a.numParams == b.numParams &&
        a.numIndices == b.numIndices && a.numMotives == b.numMotives &&
        a.numMinors == b.numMinors && a.k == b.k && a.rules.length == b.rules.length do
      throw (failAt "recursor")
    for r in a.rules, s in b.rules do
      unless original r.ctor == s.ctor && r.nfields == s.nfields do throw (failAt "rule")
      equal "recursor rule" r.rhs s.rhs
  | _, _ => throw (failAt "declaration kind")

end Fidelity

open Fidelity

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (cfg.getObjValAs? (List String) "theorem_names")
  let expected := names.map String.toName
  if expected.isEmpty || expected.eraseDups.length != expected.length then
    throw <| IO.userError "Empty or repeated list of challenge names"
  let mut imports : Array Import := #[{ module := `Challenge }]
  for line in (← IO.FS.lines "Solution.lean") do
    if line.startsWith "import TetrominoDeposition." then
      imports := imports.push { module := (line.drop 7).toString.trimAscii.toString.toName }
  let env ← importModules imports {}
  let some di := env.getModuleIdx? `ChallengeDefs | throw <| IO.userError "Missing ChallengeDefs"
  let some ci := env.getModuleIdx? `Challenge | throw <| IO.userError "Missing Challenge"
  for i in [di, ci] do
    for imp in env.header.moduleData[i.toNat]!.imports do
      unless imp.module == `ChallengeDefs || [`Init, `Mathlib].any (·.isPrefixOf imp.module) do
        throw <| IO.userError s!"Unexpected challenge import {imp.module}"
  let mut checked := 0
  let mut aux := 0
  for n in env.header.moduleData[di.toNat]!.constNames do
    unless copied.isPrefixOf n do continue
    let c ← get env n
    if auxiliary n && c.isTheorem then
      aux := aux + 1
      continue
    check env c (← get env (original n))
    checked := checked + 1
  if checked == 0 then throw <| IO.userError "No copied definitions"
  IO.println s!"Checked {checked} copied constants. Compared {aux} auxiliary proofs by type where used."
  for n in env.header.moduleData[ci.toNat]!.constNames do
    if audit.isPrefixOf n && !expected.contains n then
      throw <| IO.userError s!"Unlisted challenge declaration {n}"
  for n in expected do
    let th := n.replacePrefix audit Name.anonymous
    unless project.isPrefixOf th && audit.isPrefixOf n && env.getModuleIdxFor? n == some ci do
      throw <| IO.userError s!"Bad challenge name or module {n}"
    let c ← get env n
    let p ← get env th
    unless c.isTheorem && p.isTheorem do throw <| IO.userError s!"Not theorems {n}, {th}"
    check env c p
    IO.println s!"OK {th}"
  IO.println s!"Fidelity check passed for {expected.length} theorem(s)."
