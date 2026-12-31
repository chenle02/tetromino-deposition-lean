#!/bin/bash
# verify.sh LOG: the lower-tier check of this package (written by `lean-pkg new`). Run it through
# `lean-pkg receipt systemd --run` from a clean checkout at the commit to certify, as the guide of lean-pkg describes:
#
#   lean-pkg receipt systemd --unit tetromino-deposition-lean-verify --commit "$(git rev-parse HEAD)" --log ../tetromino-deposition-lean-verify/verify.log \
#     --stdout ../tetromino-deposition-lean-verify/unit.out --stderr ../tetromino-deposition-lean-verify/unit.err --run -- bash verify.sh ../tetromino-deposition-lean-verify/verify.log
#
# What the receipt reads; keep these lines as they are:
#   stdout: exactly one line each of pre-manifest-sha256, post-manifest-sha256, verify-log-sha256
#   stderr: empty (every tool writes into the log)
#   the log: checker:, commit:, lean-toolchain:, the build between lean-pkg-build: begin / end (a fresh
#            build: Lake must compile the package's modules, not restore them), sorry-count:, axioms:, and
#            the claim-axioms lines of every claim in claims.yaml, read from the built environment, and
#            the hyp-probe/1 section after them (the Challenge, when built for it, goes to a side log
#            beside LOG, hyp-challenge-build.log, never into LOG), and, when lean-pkg-controls.yaml is
#            tracked, the controls/1 section (each declared control run alone)
set -euo pipefail
export LC_ALL=C LANG=C
unset LANGUAGE
LOG=${1:?usage: bash verify.sh LOG}
# What the receipt certifies: every file of the library, and the axioms report Audit.lean (the Challenge's
# sorry is by design and is judged by comparator-receipt, not here).
MODULES="TetrominoDeposition"
# Per-claim axioms read from the built environment (lean-pkg's ClaimAxioms.lean, core Lean only):
# `claim-axioms: NAME AXIOMS` / `claim-missing: NAME` for every claim of claims.yaml, then
# `claim-axioms-done: N`. The receipt refuses a missing or unchecked claim and sorryAx.
claims_decls() {
  awk 'function val(s) {
  sub(/^[A-Za-z_]+:[ \t]*/, "", s); sub(/[ \t]+#.*$/, "", s); sub(/[ \t\r]+$/, "", s)
  if (s ~ /^".*"$/ || s ~ /^'\''.*'\''$/) s = substr(s, 2, length(s) - 2)
  return s
}
function flush() { if (decl != "") print decl "\t" file; decl = ""; file = "" }
BEGIN { item = -1; key = -1 }
/^[ \t]*#/ || /^[ \t\r]*$/ { next }
/^claims:/ { inl = 1; next }
inl && /^[^ \t-]/ { flush(); inl = 0 }
!inl { next }
{
  match($0, /^ */); ind = RLENGTH; rest = substr($0, ind + 1)
  if (rest ~ /^- /) {
    if (item < 0) item = ind
    if (ind == item) { flush(); match(rest, /^- +/); ind = ind + RLENGTH; rest = substr(rest, RLENGTH + 1); key = ind }
  }
  if (ind == key) {
    if (rest ~ /^decl:/) decl = val(rest)
    else if (rest ~ /^file:/) file = val(rest)
  }
}
END { flush() }' "$1"
}
claim_axioms_run() {
  [ -f claims.yaml ] || return 0
  local pairs names mods
  pairs=$(claims_decls claims.yaml)
  if [ -z "$pairs" ]; then echo "claim-axioms-done: 0" >>"$1"; return 0; fi
  names=$(printf '%s\n' "$pairs" | cut -f1)
  mods=$(printf '%s\n' "$pairs" | cut -f2 | grep '\.lean$' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort -u || true)
  mkdir -p "$2"
  cat >"$2/ClaimAxioms.lean" <<'LEAN_PKG_CLAIM_AXIOMS'
/-
Copyright 2026 Le Chen. SPDX-License-Identifier: Apache-2.0
-/
-- lean_pkg.claim_axioms: the Lean half. Read-only probe of a compiled environment.
--
-- Usage: LEAN_PATH=<the package's> lean --run ClaimAxioms.lean MOD [MOD ...] -- NAME [NAME ...]
--
-- Imports MOD... exactly as `import MOD` would (data only: no extension state is loaded and no
-- initializer runs, so Lean walks every constant body itself instead of reading axiom lists cached in
-- the .olean files), then runs core Lean's `collectAxioms` on every NAME and prints one line per name:
--   claim-axioms: NAME AX1,AX2,...   (sorted; `none` when it depends on no axiom)
--   claim-missing: NAME              (no constant of that name in the environment)
-- and a final `claim-axioms-done: N` line (N = the number of names). A run without that line is
-- incomplete; lean_pkg/claim_axioms.py refuses it. Nothing is judged here. Core Lean only.
import Lean

open Lean

/-- The monad `collectAxioms` needs: an environment that can be read. -/
abbrev ClaimAxiomsM := StateM Environment

instance : MonadEnv ClaimAxiomsM where
  getEnv := get
  modifyEnv f := modify f

def main (args : List String) : IO UInt32 := do
  let mods := args.takeWhile (· != "--")
  let names := (args.dropWhile (· != "--")).drop 1
  if mods.isEmpty || names.isEmpty then
    IO.eprintln "usage: lean --run ClaimAxioms.lean MOD [MOD ...] -- NAME [NAME ...]"
    return 2
  initSearchPath (← findSysroot)
  let imports := mods.toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules imports {} (loadExts := false)
  let mut n := 0
  for s in names do
    n := n + 1
    let name := s.toName
    if (env.find? name).isNone then
      IO.println s!"claim-missing: {s}"
    else
      let (axs, _) := (collectAxioms name : ClaimAxiomsM (Array Name)).run env
      let sorted := (axs.map toString).qsort (· < ·)
      let shown := if sorted.isEmpty then "none" else ",".intercalate sorted.toList
      IO.println s!"claim-axioms: {s} {shown}"
  IO.println s!"claim-axioms-done: {n}"
  return 0
LEAN_PKG_CLAIM_AXIOMS
  # shellcheck disable=SC2086 # one word per module and per name
  ${RUN:-} env LEAN_PATH="$3" lean --run "$2/ClaimAxioms.lean" $mods -- $names >>"$1" 2>&1
}
# Conditional-claim facts read from the built environment (lean-pkg's HypProbe.lean, core Lean only):
# the `== lean-pkg hypotheses (hyp-probe/1) ==` section, one `hyp-*: {json}` line
# per fact, then `hyp-done`. The Challenge is built into a side log, never into this log.
hyp_json_str() {
  printf '"%s"' "$(printf '%s' "$1" | tr -d '\000-\037' | sed -e 's/\\/\\\\/g' -e 's/"/\\"/g')"
}
hyp_error() {   # OUT PHASE EXIT FILE...: one hyp-error line, the first error line without paths
  local out=$1 phase=$2 rc=$3 msg
  shift 3
  msg=$(cat "$@" 2>/dev/null | grep -m1 -i 'error' | sed -e 's#[^ ]*/##g' | cut -c1-200 || true)
  echo "hyp-error: {\"phase\":\"$phase\",\"message\":$(hyp_json_str "exit $rc${msg:+: $msg}")}" >>"$out"
}
hypotheses_run() {
  [ -f claims.yaml ] || return 0
  local dir=$2 side=${4:-$2/hyp-challenge-build.log} pairs names mods rc cfgs="" cfg m ok built=1 decls chal list=""
  mkdir -p "$dir"
  local out="$dir/hyp.out" part="$dir/hyp.part" err="$dir/hyp.err"
  : >"$out"
  cat >"$dir/HypProbe.lean" <<'LEAN_PKG_HYP_PROBE'
/-
Copyright 2026 Le Chen. SPDX-License-Identifier: Apache-2.0
-/
-- lean_pkg.hypotheses: the Lean half (the `hyp-probe/1` section of the verify log).
-- Read-only probe of a compiled environment. Lean prints facts; lean_pkg/hypotheses.py judges them.
--
-- Usage (LEAN_PATH=<the package's>):
--   lean --run HypProbe.lean decl MOD [MOD ...] -- NAME [NAME ...]
--       imports MOD... and prints, for every NAME, one line
--         hyp-decl: {"v":1,"theorem":N,"binders":[{"i","head","kind","module","explicit"}...],"data_binders":k}
--         hyp-missing: {"v":1,"theorem":N}            (no constant of that name)
--   lean --run HypProbe.lean modules CFG [CFG ...]
--       reads each comparator configuration (JSON) and prints `challenge-module: M` for its `challenge_module`,
--       each module once (for the job, which builds them outside the sealed log; never part of the log).
--   lean --run HypProbe.lean challenge CFG [CFG ...]
--       imports every configuration's Challenge module into one environment and prints
--         hyp-challenge: {... as hyp-decl ..., "config":C}  (once per name of each configuration's theorem_names)
--       then positive facts only, over the distinct Challenge theorems:
--         hyp-corollary: {"corollary":T',"of":T,"drops":[H...],"binders":[i...]}
--         hyp-proof: {"proof":P,"proves":H}
--         hyp-witness: {"witness":W,"of":T}
--         hyp-skip: {"theorem":T,"reason":R}           (more than MAX_HYPS distinct hypothesis constants, or
--                                                        the witness search ran out of its heartbeats: the
--                                                        reason then starts with WITNESS_SKIP)
--         hyp-error: {"phase":"challenge","message":M}  (a configured name that is not in the environment)
-- The header line and the final `hyp-done` line are written by the job (hypotheses.job_sh), which counts
-- these lines. A run that fails (exit code not 0) is replaced by one `hyp-error` line there.
--
-- Heartbeats: every step on one theorem (its binders, its witness type) gets its own budget, counted from the
-- step's start, not from process start: the import, the pure subset search and earlier theorems do not use it
-- up (a package with 83 Challenge theorems ran out of one shared default budget). The budget is Lean's default
-- maxHeartbeats (200000), or LEAN_PKG_HYP_HEARTBEATS when set (same unit), and the skip reason names it.
--
-- Comparison: `Expr.eqv` (`==`: binder names and annotations ignored), plus
-- equal binder annotations on the outer binders, plus the other theorem's universe parameters renamed
-- positionally. No unfolding, no `whnf`, no `isDefEq`. Only non-dependent binders are dropped. Core Lean only.
import Lean

open Lean Meta

namespace HypProbe

/-- Above this many distinct hypothesis constants the 2^m subset search is not run (`hyp-skip`). -/
def MAX_HYPS : Nat := 12

/-- How a `hyp-skip` reason for a witness search that ran out of heartbeats starts
(lean_pkg.hypotheses.WITNESS_SKIP). -/
def WITNESS_SKIP : String := "the witness search ran out of heartbeats"

/-- The budget of one step, in maxHeartbeats units: LEAN_PKG_HYP_HEARTBEATS, else Lean's default. -/
def budget : IO Nat := do
  return ((← IO.getEnv "LEAN_PKG_HYP_HEARTBEATS").bind String.toNat?).getD maxHeartbeats.defValue

/-- `x` with its own heartbeat budget, counted from now. -/
def step (x : MetaM α) : MetaM α := withCurrHeartbeats x

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- A JSON string. -/
def js (s : String) : String := (Json.str s).compress

def str (n : Name) : String := js n.toString

/-- A JSON object of already rendered values, its keys in the given order, compact. -/
def obj (pairs : List (String × String)) : String :=
  "{" ++ ",".intercalate (pairs.map fun (k, v) => js k ++ ":" ++ v) ++ "}"

def arr (xs : Array String) : String := "[" ++ ",".intercalate xs.toList ++ "]"

def line (tag : String) (pairs : List (String × String)) : IO Unit :=
  IO.println s!"{tag}: {obj pairs}"

/-- One `Prop` binder headed by a constant: its position, head, the head's kind and module, explicitness. -/
structure Hyp where
  i : Nat
  head : Name
  explicit : Bool

/-- The binders of a type's telescope (not unfolded): the `Prop` binders headed by a constant, and the number
of binders that are not `Prop`s. -/
def binders (ty : Expr) : MetaM (Array Hyp × Nat) :=
  forallTelescope ty fun xs _ => do
    let mut out := #[]
    let mut data := 0
    for h : i in [0:xs.size] do
      let d ← xs[i].fvarId!.getDecl
      let t := d.type
      if ← isProp t then
        let f := t.getAppFn
        if f.isConst then
          out := out.push { i, head := f.constName!, explicit := d.binderInfo.isExplicit }
      else
        data := data + 1
    return (out, data)

def moduleOf (env : Environment) (c : Name) : String :=
  match env.getModuleIdxFor? c with
  | some idx => (env.allImportedModuleNames[idx.toNat]?.map toString).getD ""
  | none => ""

def binderJson (env : Environment) (h : Hyp) : String :=
  let k := (env.find? h.head).map kindOf |>.getD "missing"
  obj [("i", toString h.i), ("head", str h.head), ("kind", js k), ("module", js (moduleOf env h.head)),
    ("explicit", toString h.explicit)]

/-- The `hyp-decl` / `hyp-challenge` keys of a constant. -/
def declPairs (env : Environment) (thm : Name) (ty : Expr) : MetaM (List (String × String)) := do
  let (hs, data) ← binders ty
  return [("v", "1"), ("theorem", str thm), ("binders", arr (hs.map (binderJson env))),
    ("data_binders", toString data)]

/-- The `Prop` binders headed by a constant inside a type's conclusion: under an `∃`, or on either side of an
`∧`, at any depth (the outer telescope's own binders are hyp-decl's). Each with its path, such as
`exists>#1` (binder 1 of the telescope under the leading `∃`) or `and.2>exists>#0`. Not unfolded: an `∃` or
`∧` hidden behind a definition is not entered. A named input stated there is an assumption of the claim that
the outer telescope does not show (for example `∃ C, ∀ t, NamedInput … → …`). -/
partial def nested (path : String) (e : Expr) : MetaM (Array (String × Hyp)) :=
  forallTelescope e fun xs body => do
    let mut out := #[]
    unless path.isEmpty do
      for h : i in [0:xs.size] do
        let d ← xs[i].fvarId!.getDecl
        if ← isProp d.type then
          let f := d.type.getAppFn
          if f.isConst then
            out := out.push (s!"{path}#{i}", { i, head := f.constName!, explicit := d.binderInfo.isExplicit })
    match body.consumeMData.getAppFnArgs with
    | (``Exists, #[_, p]) =>
      out := out ++ (← lambdaTelescope p fun _ b => nested (path ++ "exists>") b)
    | (``And, #[a, b]) =>
      out := out ++ (← nested (path ++ "and.1>") a) ++ (← nested (path ++ "and.2>") b)
    | _ => pure ()
    return out

/-- The `nested-hyp` / `nested-hyp-challenge` keys of a constant: its `nested` binders. -/
def nestedPairs (env : Environment) (thm : Name) (ty : Expr) : MetaM (List (String × String)) := do
  let hs ← nested "" ty
  let js' := hs.map fun (p, h) =>
    let k := (env.find? h.head).map kindOf |>.getD "missing"
    obj [("path", js p), ("head", str h.head), ("kind", js k), ("module", js (moduleOf env h.head))]
  return [("v", "1"), ("theorem", str thm), ("binders", arr js')]

/-- `ty` without the outer binders at the positions `drop` selects, or none when a kept binder or the body
mentions a dropped one. -/
partial def dropAt (drop : Nat → Bool) : Nat → Expr → Option Expr
  | i, .forallE n t b bi =>
    if drop i then
      if b.hasLooseBVar 0 then none else dropAt drop (i + 1) (b.lowerLooseBVars 1 1)
    else (dropAt drop (i + 1) b).map fun b' => .forallE n t b' bi
  | _, e => some e

/-- The binder annotations of the outer binders. -/
def infos : Expr → List BinderInfo
  | .forallE _ _ b bi => bi :: infos b
  | _ => []

/-- `Expr.eqv` plus equal outer binder annotations. -/
def same (a b : Expr) : Bool := a == b && infos a == infos b

/-- `ci`'s type with its universe parameters renamed positionally to `us` (same count), else unchanged. -/
def typeAt (ci : ConstantInfo) (us : List Name) : Expr :=
  if ci.levelParams.length == us.length then ci.instantiateTypeLevelParams (us.map mkLevelParam) else ci.type

/-- The expected witness type of `ty`: `∃` over its non-`Prop` binders in order, of the right-nested `∧` of all
its `Prop` binders in order; none when there is no `Prop` binder or the result would mention a proof. -/
def witnessType (ty : Expr) : MetaM (Option Expr) :=
  forallTelescope ty fun xs _ => do
    let mut data := #[]
    let mut props := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then props := props.push t else data := data.push x
    if props.isEmpty then return none
    let conj := props.pop.foldr (fun p acc => mkAnd p acc) props.back!
    let mut body := conj
    for x in data.reverse do
      body ← mkAppM ``Exists #[← mkLambdaFVars #[x] body]
    body ← instantiateMVars body
    if body.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then return none
    return some body

/-- The subsets of `xs` (as lists, in `xs` order), the empty one first. -/
def subsets : List Name → List (List Name)
  | [] => [[]]
  | x :: rest => let r := subsets rest; r ++ r.map (x :: ·)

def runDecl (names : List String) : MetaM Unit := do
  let env ← getEnv
  for s in names do
    let n := s.toName
    match env.find? n with
    | none => line "hyp-missing" [("v", "1"), ("theorem", js s)]
    | some ci =>
      line "hyp-decl" (← step (declPairs env n ci.type))
      line "nested-hyp" (← step (nestedPairs env n ci.type))

structure Config where
  path : String
  challenge : Name
  names : Array Name

def readConfig (path : String) : IO Config := do
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text |>.mapError fun e => s!"{path}: not JSON: {e}")
  let m ← IO.ofExcept (j.getObjValAs? String "challenge_module"
    |>.mapError fun _ => s!"{path}: no string challenge_module")
  let ns ← IO.ofExcept (j.getObjValAs? (Array String) "theorem_names"
    |>.mapError fun _ => s!"{path}: theorem_names is not a list of strings")
  return { path, challenge := m.toName, names := ns.map String.toName }

def runChallenge (cfgs : Array Config) : MetaM Unit := do
  let env ← getEnv
  let mut thms : Array Name := #[]
  for c in cfgs do
    for n in c.names do
      match env.find? n with
      | none =>
        line "hyp-error" [("phase", js "challenge"),
          ("message", js s!"{n} (theorem_names of {c.path}) is not in the Challenge environment")]
      | some ci =>
        line "hyp-challenge" ((← step (declPairs env n ci.type)) ++ [("config", js c.path)])
        line "nested-hyp-challenge" ((← step (nestedPairs env n ci.type)) ++ [("config", js c.path)])
        unless thms.contains n do thms := thms.push n
  -- the binders of every distinct Challenge theorem, and every hypothesis constant
  let mut info : Array (Name × ConstantInfo × Array Hyp) := #[]
  let mut heads : Array Name := #[]
  for n in thms do
    let ci := (env.find? n).get!
    let (hs, _) ← step (binders ci.type)
    info := info.push (n, ci, hs)
    for h in hs do
      unless heads.contains h.head do heads := heads.push h.head
  -- hyp-corollary: T' is T with every binder headed by a constant of S removed (S non-empty)
  for (t, tci, hs) in info do
    let consts := hs.foldl (fun acc h => if acc.contains h.head then acc else acc.push h.head) #[]
    if consts.size > MAX_HYPS then
      line "hyp-skip" [("theorem", str t), ("reason", js
        s!"{consts.size} distinct hypothesis constants, more than {MAX_HYPS}: the corollary search is not run")]
      continue
    for s in subsets consts.toList do
      if s.isEmpty then continue
      let pos := hs.filter (s.contains ·.head) |>.map (·.i)
      let some dropped := dropAt (pos.contains ·) 0 tci.type | continue
      for (c, cci, _) in info do
        if c == t then continue
        if same dropped (typeAt cci tci.levelParams) then
          line "hyp-corollary" [("corollary", str c), ("of", str t),
            ("drops", arr (s.toArray.map str)), ("binders", arr (pos.map toString))]
  -- hyp-proof: a theorem whose type is exactly a hypothesis constant
  for (p, pci, _) in info do
    match pci.type with
    | .const h _ => if heads.contains h then line "hyp-proof" [("proof", str p), ("proves", str h)]
    | _ => pure ()
  -- hyp-witness: a theorem whose type is the expected witness type of a conditional theorem
  for (t, tci, hs) in info do
    if hs.isEmpty then continue
    -- a heartbeat timeout is a runtime exception, which `try ... catch` does not catch
    let r ← tryCatchRuntimeEx (step do return Except.ok (← try witnessType tci.type catch _ => pure none))
      fun e => if e.isMaxHeartbeat then return Except.error () else throw e
    if let .error () := r then
      line "hyp-skip" [("theorem", str t), ("reason", js
        s!"{WITNESS_SKIP} (maxHeartbeats {← budget}): its witness facts are not read")]
      continue
    let .ok (some w) := r | continue
    for (c, cci, _) in info do
      if c == t then continue
      if typeAt cci tci.levelParams == w then
        line "hyp-witness" [("witness", str c), ("of", str t)]

def runMeta (env : Environment) (x : MetaM Unit) : IO Unit := do
  let ctx : Core.Context := { fileName := "<hypprobe>", fileMap := default,
                              maxHeartbeats := (← budget) * 1000, initHeartbeats := ← IO.getNumHeartbeats }
  let _ ← (x.run' {}).toIO ctx { env := env }

def importAll (mods : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (mods.map fun m => ({ module := m } : Import)) {} (loadExts := false)

end HypProbe

open HypProbe in
def main (args : List String) : IO UInt32 := do
  match args with
  | "decl" :: rest =>
    let mods := rest.takeWhile (· != "--")
    let names := (rest.dropWhile (· != "--")).drop 1
    if mods.isEmpty || names.isEmpty then
      IO.eprintln "usage: lean --run HypProbe.lean decl MOD [MOD ...] -- NAME [NAME ...]"
      return 2
    let env ← importAll (mods.toArray.map String.toName)
    runMeta env (runDecl names)
    return 0
  | "modules" :: cfgs@(_ :: _) =>
    let mut seen : Array Name := #[]
    for p in cfgs do
      let c ← readConfig p
      unless seen.contains c.challenge do
        seen := seen.push c.challenge
        IO.println s!"challenge-module: {c.challenge}"
    return 0
  | "challenge" :: cfgs@(_ :: _) =>
    let cs ← cfgs.toArray.mapM readConfig
    let mods := cs.foldl (fun acc c => if acc.contains c.challenge then acc else acc.push c.challenge) #[]
    let env ← importAll mods
    runMeta env (runChallenge cs)
    return 0
  | _ =>
    IO.eprintln "usage: lean --run HypProbe.lean (decl MOD... -- NAME... | modules CFG... | challenge CFG...)"
    return 2
LEAN_PKG_HYP_PROBE
  pairs=$(claims_decls claims.yaml)
  if [ -n "$pairs" ]; then
    names=$(printf '%s\n' "$pairs" | cut -f1)
    mods=$(printf '%s\n' "$pairs" | cut -f2 | grep '\.lean$' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort -u || true)
    rc=0
    # shellcheck disable=SC2086 # one word per module and per name
    ${RUN:-} env LEAN_PATH="$3" lean --run "$dir/HypProbe.lean" decl $mods -- $names >"$part" 2>"$err" || rc=$?
    if [ "$rc" = 0 ]; then grep -E '^(hyp-[a-z-]+|nested-hyp|nested-hyp-challenge): ' "$part" >>"$out" || true
    else hyp_error "$out" decl "$rc" "$part" "$err"; fi
  fi
  if grep -Eq '^[[:blank:]-]+(hypotheses|discharges|witness):' claims.yaml; then
    for cfg in comparator*.json comparator/config*.json; do
      if [ -f "$cfg" ]; then cfgs="$cfgs $cfg"; list="$list${list:+,}$(hyp_json_str "$cfg")"; fi
    done
    if [ -n "$cfgs" ]; then
      rc=0
      # shellcheck disable=SC2086 # one word per configuration
      ${RUN:-} env LEAN_PATH="$3" lean --run "$dir/HypProbe.lean" modules $cfgs >"$part" 2>"$err" || rc=$?
      if [ "$rc" != 0 ]; then hyp_error "$out" challenge "$rc" "$part" "$err"
      else
        sed -n 's/^challenge-module: //p' "$part" >"$dir/modules"
        : >"$side"
        while IFS= read -r m; do
          ok=true
          ${RUN:-} lake build "$m" </dev/null >>"$side" 2>&1 || { ok=false; built=0; }
          echo "hyp-challenge-build: {\"module\":$(hyp_json_str "$m"),\"ok\":$ok}" >>"$out"
        done <"$dir/modules"
        if [ "$built" = 1 ]; then
          rc=0
          # shellcheck disable=SC2086 # one word per configuration
          ${RUN:-} env LEAN_PATH="$3" lean --run "$dir/HypProbe.lean" challenge $cfgs >"$part" 2>"$err" || rc=$?
          if [ "$rc" = 0 ]; then grep -E '^(hyp-[a-z-]+|nested-hyp|nested-hyp-challenge): ' "$part" >>"$out" || true
          else hyp_error "$out" challenge "$rc" "$part" "$err"; fi
        else
          echo "hyp-error: {\"phase\":\"challenge\",\"message\":\"a Challenge module did not build (its output: the side log hyp-challenge-build.log)\"}" >>"$out"
        fi
      fi
    fi
  fi
  decls=$(grep -c -E '^hyp-(decl|missing): ' "$out" || true)
  chal=$(grep -c '^hyp-challenge: ' "$out" || true)
  {
    echo "== lean-pkg hypotheses (hyp-probe/1) =="
    cat "$out"
    echo "hyp-done: {\"v\":1,\"decls\":$decls,\"challenge\":$chal,\"configs\":[$list]}"
  } >>"$1"
}
# Declared controls: the `== lean-pkg controls (controls/1) ==` section, one `ctl:` line
# per control of lean-pkg-controls.yaml, run one at a time, then `ctl-done`.
ctl_json_str() {
  printf '"%s"' "$(printf '%s' "$1" | tr -d '\000-\037' | sed -e 's/\\/\\\\/g' -e 's/"/\\"/g')"
}
controls_list() {
  awk '
function flush() {
  if (id != "") printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n", id, kind, file, (to == "" ? "300" : to), e(expect), e(thm), e(tgt)
  id = ""; kind = ""; file = ""; to = ""; expect = ""; thm = ""; tgt = ""
}
function e(v) { return v == "" ? "-" : v }   # bash read collapses empty tab-separated fields
function list(v) { gsub(/^\[|\]$/, "", v); gsub(/[ ]*,[ ]*/, " ", v); gsub(/^ +| +$/, "", v); return v }
/^  - id: / { flush(); id = substr($0, 9); sub(/[ \r]+$/, "", id); next }
/^    kind: / { kind = substr($0, 11); sub(/[ \r]+$/, "", kind); next }
/^    file: / { file = substr($0, 11); sub(/[ \r]+$/, "", file); next }
/^    timeout: / { to = substr($0, 14); sub(/[ \r]+$/, "", to); next }
/^    expect: / { expect = substr($0, 13); sub(/[ \r]+$/, "", expect); gsub(/^"|"$/, "", expect); next }
/^    theorem: / { thm = substr($0, 14); sub(/[ \r]+$/, "", thm); thm = list(thm); next }
/^    targets: / { tgt = substr($0, 14); sub(/[ \r]+$/, "", tgt); tgt = list(tgt); next }
END { flush() }
' "$1"
}
controls_run() {
  [ -f lean-pkg-controls.yaml ] || return 0
  local dir=$2 out sha t0 t1 secs id kind file to expect thms tgts rc args msg n=0 ok=0 tstart tend
  mkdir -p "$dir"
  out="$dir/ctl.out"
  : >"$out"
  cat >"$dir/ControlsProbe.lean" <<'LEAN_PKG_CONTROLS_PROBE'
/-
Copyright 2026 Le Chen. SPDX-License-Identifier: Apache-2.0
-/
-- lean_pkg.controls: the Lean half (the `controls/1` section of the verify log).
-- Elaborates ONE control file, as `lean FILE` would, with info trees on, and prints one line of facts:
--
--   lean --run ControlsProbe.lean KIND FILE BUILD_DIR [--theorem N]... [--target N]... [--expect S]
--     KIND      must-fail | refutes | compiles
--     BUILD_DIR the package's own build directory (<package>/.lake/build): a target must be declared in a
--               module whose .olean lies under it (the package's own library, any lean_lib)
--   prints
--     ctl-facts: {"exit":E,"errors":N,"first_error":T|null,"first_kind":K|null,"setup_error":S|null,
--                 "expect":"matched"|"not-matched"|"absent","sorry":B,"theorems":{N:{"found":B,"negation":B,
--                 "axioms":[...]}},"other_axioms":[...],"axioms":[...],"targets":{N:W|null},"ok":B,
--                 "message":M|null}
-- Run with LEAN_PATH=<the package's>. The job (controls.job_sh) adds id, kind, file, sha256 and seconds and
-- writes the `ctl:` line; a run that fails (exit code not 0, or a timeout) is replaced by a failed `ctl:`
-- line there. Core Lean only.
import Lean

open Lean Elab Meta

namespace ControlsProbe

def js (s : String) : String := (Json.str s).compress

def obj (pairs : List (String × String)) : String :=
  "{" ++ ",".intercalate (pairs.map fun (k, v) => js k ++ ":" ++ v) ++ "}"

def arr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def bool (b : Bool) : String := if b then "true" else "false"

def opt (o : Option String) : String := o.map js |>.getD "null"

/-- Path prefixes removed: a whitespace-separated token with a `/` that starts with `/` (optionally quoted) is
replaced by its last component, so no host path reaches the sealed log. -/
def stripPaths (s : String) : String :=
  let tok (t : String) : String :=
    let q := t.startsWith "'" || t.startsWith "`" || t.startsWith "\""
    let core := if q then (t.drop 1).toString else t
    -- a path: a leading `/` followed by a name character (so `1 / 2` and `a/b` are left alone)
    let isPath := core.startsWith "/" && core.length > 1 &&
      (let c := (core.drop 1).front; c.isAlphanum || c == '.' || c == '_' || c == '-' || c == '~')
    if isPath then
      let last := (core.splitOn "/").getLast!
      (if q then (t.take 1).toString else "") ++ last
    else t
  "\n".intercalate ((s.splitOn "\n").map fun l => " ".intercalate ((l.splitOn " ").map tok))

/-- The setup-error list, case-insensitive; the canonical form is
lean_pkg/controls.py SETUP_PATTERNS, and a test checks that both judge the same sample texts alike. -/
def setupError (text kind : String) : Option String := Id.run do
  let t := text.toLower
  let has (s : String) : Bool := (t.splitOn s).length > 1
  for (n, e) in [("lean.unknownIdentifier", "lean.unknownIdentifier"), ("lean.invalidField", "lean.invalidField"),
                 ("lean.invalidDottedIdent", "lean.invalidDottedIdent")] do
    if kind == n || kind == n ++ "._namedError" then return some e
  for w in ["identifier", "constant", "namespace", "tactic", "module"] do
    if has ("unknown " ++ w) then return some "unknown (identifier|constant|namespace|tactic|module)"
  if has "invalid field" then return some "invalid field"
  if has "unexpected token" then return some "unexpected token"
  if has "unexpected end of input" then return some "unexpected end of input"
  if has "unknown option" then return some "unknown option"
  if has "unknown attribute" then return some "unknown attribute"
  if has "object file" && has "does not exist" then return some "object file .* does not exist"
  if has "(deterministic) timeout" then return some "\\(deterministic\\) timeout"
  if has "deterministic timeout" then return some "deterministic timeout"
  if has "maximum recursion" then return some "maximum recursion"
  return none

structure Msg where
  severity : MessageSeverity
  kind : String
  text : String
  pos : Position

def isError (m : Msg) : Bool := m.severity == .error

/-- Elaborate FILE as `lean FILE` does: the same processor (`Language.Lean.process`, so a `module` header is
handled as Lean handles it), elaboration not async (deterministic), every snapshot's messages and info tree. -/
def runFile (path : String) : IO (Environment × Array Msg × Array InfoTree × FileMap) := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let opts := Elab.async.set ({} : Options) false
  let setup (stx : HeaderSyntax) : Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) :=
    return .ok { imports := stx.imports, isModule := stx.isModule, mainModuleName := `_lean_pkg_control,
                 opts, trustLevel := 1024, plugins := #[] }
  let snap ← Language.Lean.process setup none { inputCtx with }
  let snaps := Language.toSnapshotTree snap
  let all := snaps.getAll
  let mut msgs := #[]
  let mut trees := #[]
  for s in all do
    for m in s.diagnostics.msgLog.toList do
      msgs := msgs.push { severity := m.severity, kind := toString m.data.kind, text := ← m.data.toString,
                          pos := m.pos }
    if let some t := s.infoTree? then trees := trees.push t
  let env ← match Language.Lean.waitForFinalCmdState? snap with
    | some cs => pure cs.env
    | none => mkEmptyEnvironment
  return (env, msgs, trees, inputCtx.fileMap)

/-- The constants of the terms elaborated inside `r` (a source range) of a tree, split by whether they lie in
`sig` (the command's signature range) or not. -/
partial def treeConsts (sig : Option (String.Pos.Raw × String.Pos.Raw)) (t : InfoTree)
    : NameSet × NameSet :=
  t.foldInfo (init := ({}, {})) fun _ i (st, pf) =>
    match i with
    | .ofTermInfo ti =>
      let cs := ti.expr.getUsedConstants
      let inSig := match sig, ti.stx.getPos?, ti.stx.getTailPos? with
        | some (a, b), some p, some q => a ≤ p && q ≤ b
        | _, _, _ => false
      if inSig then (cs.foldl (·.insert ·) st, pf) else (st, cs.foldl (·.insert ·) pf)
    | _ => (st, pf)

/-- The command syntax a tree is about (the outer command node), if any. -/
def treeStx? : InfoTree → Option Syntax
  | .context _ t => treeStx? t
  | .node (.ofCommandInfo ci) _ => some ci.stx
  | _ => none

def sigRange (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  let s ← stx.find? fun n => n.getKind == ``Parser.Command.declSig || n.getKind == ``Parser.Command.optDeclSig
  return (← s.getPos?, ← s.getTailPos?)

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := { fileName := "<controlsprobe>", fileMap := default }
  let (a, _) ← x.toIO ctx { env := env }
  return a

def isNegation (env : Environment) (ty : Expr) : IO Bool :=
  runCore env <| MetaM.run' (forallTelescope ty fun _ body => do
    let body ← instantiateMVars body
    return body.isConstOf ``False || body.isAppOfArity ``Not 1 || body.isAppOfArity ``Ne 3 : MetaM Bool)

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) :=
  runCore env (collectAxioms n)

def STANDARD : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def ownModule (env : Environment) (buildDir : String) (n : Name) : IO Bool := do
  match env.getModuleIdxFor? n with
  | none => return false
  | some idx =>
    let mod := env.header.moduleNames[idx.toNat]!
    try
      let p ← findOLean mod
      let abs ← IO.FS.realPath p
      let bd ← IO.FS.realPath buildDir
      return abs.toString.startsWith (bd.toString ++ "/")
    catch _ => return false

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | kind :: file :: buildDir :: rest =>
    unless kind == "must-fail" || kind == "refutes" || kind == "compiles" do
      IO.eprintln s!"unknown kind {kind}"; return 2
    let mut thms : Array Name := #[]
    let mut targets : Array Name := #[]
    let mut expect : Option String := none
    let mut r := rest
    while !r.isEmpty do
      match r with
      | "--theorem" :: n :: t => thms := thms.push n.toName; r := t
      | "--target" :: n :: t => targets := targets.push n.toName; r := t
      | "--expect" :: s :: t => expect := some s; r := t
      | _ => IO.eprintln "usage: lean --run ControlsProbe.lean KIND FILE BUILD_DIR [--theorem N]... [--target N]... [--expect S]"; return 2
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let (env, msgs, trees, fm) ← runFile file
    let errs := msgs.filter isError
    let exitCode := if errs.isEmpty then 0 else 1
    let first := errs[0]?
    let setup := errs.findSome? fun m => setupError m.text m.kind
    let firstText := first.map fun m => ((stripPaths m.text).take 400).toString
    let expectState := match expect, first with
      | none, _ => "absent"
      | some e, some m => if (m.text.splitOn e).length > 1 then "matched" else "not-matched"
      | some _, none => "not-matched"
    let sorryMsg := msgs.any fun m =>
      (m.text.splitOn "declaration uses 'sorry'").length > 1 || (m.text.splitOn "declaration uses `sorry`").length > 1
    -- the declarations the file adds
    let added := env.constants.map₂.foldl (fun acc n _ => acc.push n) (#[] : Array Name)
    let mut thmFacts : List String := []
    let mut allAx : NameSet := {}
    let mut otherAx : NameSet := {}
    let mut sorryAx := false
    for n in added do
      let ax ← axiomsOf env n
      if ax.contains ``sorryAx then sorryAx := true
      allAx := ax.foldl (·.insert ·) allAx
      unless thms.contains n do otherAx := ax.foldl (·.insert ·) otherAx
    let mut thmsOk := true
    for n in thms do
      match env.find? n with
      | some (.thmInfo ti) =>
        let neg ← isNegation env ti.type
        let ax ← axiomsOf env n
        unless neg && ax.all STANDARD.contains do thmsOk := false
        thmFacts := thmFacts ++ [js n.toString ++ ":" ++ obj [("found", "true"), ("negation", bool neg),
          ("axioms", arr ((ax.qsort Name.lt).toList.map (js ·.toString)))]]
      | _ =>
        thmsOk := false
        thmFacts := thmFacts ++ [js n.toString ++ ":" ++ obj [("found", "false"), ("negation", "false"),
          ("axioms", "[]")]]
    -- targets
    let mut tgtFacts : List String := []
    let mut tgtsOk := true
    let firstTree := first.bind fun m =>
      trees.find? fun t => match treeStx? t with
        | some stx => match stx.getPos?, stx.getTailPos? with
          | some a, some b => let p := fm.ofPosition m.pos; a ≤ p && p ≤ b
          | _, _ => false
        | none => false
    for tgt in targets do
      let own ← ownModule env buildDir tgt
      let mut whereFound : Option String := none
      if own then
        if kind == "must-fail" then
          if let some t := firstTree then
            let (st, pf) := treeConsts ((treeStx? t).bind sigRange) t
            if st.contains tgt then whereFound := some "statement"
            else if pf.contains tgt then whereFound := some "proof"
        else
          for n in added do
            if let some ci := env.find? n then
              let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
              if used.contains tgt then
                if thms.contains n then whereFound := some "negation"
                else if whereFound.isNone then whereFound := some "other"
          if whereFound.isNone then
            for t in trees do
              let (st, pf) := treeConsts none t
              if st.contains tgt || pf.contains tgt then whereFound := some "other"
      if whereFound.isNone then tgtsOk := false
      tgtFacts := tgtFacts ++ [js tgt.toString ++ ":" ++ opt whereFound]
    let usesSorry := sorryMsg || sorryAx
    let stdOnly (s : NameSet) := s.toList.all STANDARD.contains
    let (ok, message) : Bool × Option String :=
      if let some e := setup then (false, some s!"setup error: {e}")
      else if kind == "must-fail" then
        if exitCode == 0 then (false, some "the file compiled")
        else if expectState == "not-matched" then (false, some "expect not found in the first error message")
        else if !tgtsOk then (false, some "a target was not found in the failing command")
        else (true, none)
      else if exitCode != 0 then (false, some (firstText.getD "error"))
      else if usesSorry then (false, some "the file uses sorry")
      else if kind == "refutes" && !thmsOk then (false, some "a listed theorem is missing, not a negation, or uses a non-standard axiom")
      else if !stdOnly (if kind == "refutes" then otherAx else allAx) then (false, some "a declaration uses a non-standard axiom")
      else if !tgtsOk then (false, some "a target was not found")
      else (true, none)
    let pairs : List (String × String) :=
      [("exit", toString exitCode), ("errors", toString errs.size), ("first_error", opt firstText),
       ("first_kind", opt (first.map (·.kind))), ("setup_error", opt setup), ("expect", js expectState),
       ("sorry", bool usesSorry)] ++
      (if kind == "refutes" then [("theorems", "{" ++ ",".intercalate thmFacts ++ "}"),
         ("other_axioms", arr (otherAx.toList.map (js ·.toString) |>.mergeSort))] else []) ++
      (if kind == "compiles" then [("axioms", arr (allAx.toList.map (js ·.toString) |>.mergeSort))] else []) ++
      [("targets", if targets.isEmpty then "null" else "{" ++ ",".intercalate tgtFacts ++ "}"),
       ("ok", bool ok), ("message", opt message)]
    IO.println ("ctl-facts: " ++ obj pairs)
    return 0
  | _ =>
    IO.eprintln "usage: lean --run ControlsProbe.lean KIND FILE BUILD_DIR [--theorem N]... [--target N]... [--expect S]"
    return 2

end ControlsProbe

unsafe def main (args : List String) : IO UInt32 := ControlsProbe.main args
LEAN_PKG_CONTROLS_PROBE
  tstart=$(date +%s.%N)
  while IFS=$'\t' read -r id kind file to expect thms tgts; do
    n=$((n + 1))
    [ "$expect" = - ] && expect=""
    [ "$thms" = - ] && thms=""
    [ "$tgts" = - ] && tgts=""
    t0=$(date +%s.%N)
    if [ ! -f "$file" ]; then
      echo "ctl: {\"v\":1,\"id\":$(ctl_json_str "$id"),\"kind\":$(ctl_json_str "$kind"),\"file\":$(ctl_json_str "$file"),\"sha256\":null,\"seconds\":0,\"ok\":false,\"message\":\"the file is missing\"}" >>"$out"
      continue
    fi
    sha=$(sha256sum "$file" | cut -d' ' -f1)
    args=()
    for x in $thms; do args+=(--theorem "$x"); done
    for x in $tgts; do args+=(--target "$x"); done
    if [ -n "$expect" ]; then args+=(--expect "$expect"); fi
    rc=0
    timeout "$to" ${RUN:-} env LEAN_PATH="$3" lean --run "$dir/ControlsProbe.lean" "$kind" "$file" .lake/build "${args[@]}" </dev/null >"$dir/part" 2>"$dir/err" || rc=$?
    t1=$(date +%s.%N)
    secs=$(awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.1f", b - a }')
    if [ "$rc" = 0 ] && grep -q '^ctl-facts: {' "$dir/part"; then
      echo "ctl: {\"v\":1,\"id\":$(ctl_json_str "$id"),\"kind\":$(ctl_json_str "$kind"),\"file\":$(ctl_json_str "$file"),\"sha256\":\"$sha\",\"seconds\":$secs,$(sed -n 's/^ctl-facts: {//p' "$dir/part" | head -1)" >>"$out"
    else
      if [ "$rc" = 124 ]; then msg="timeout"
      else msg="probe exit $rc: $(cat "$dir/part" "$dir/err" | grep -m1 -i 'error' | sed -e 's#[^ ]*/##g' | cut -c1-200 || true)"; fi
      echo "ctl: {\"v\":1,\"id\":$(ctl_json_str "$id"),\"kind\":$(ctl_json_str "$kind"),\"file\":$(ctl_json_str "$file"),\"sha256\":\"$sha\",\"seconds\":$secs,\"ok\":false,\"message\":$(ctl_json_str "$msg")}" >>"$out"
    fi
  done < <(controls_list lean-pkg-controls.yaml)
  tend=$(date +%s.%N)
  ok=$(grep -c '"ok":true' "$out" || true)
  {
    echo "== lean-pkg controls (controls/1) =="
    echo "ctl-decl: {\"v\":1,\"file\":\"lean-pkg-controls.yaml\",\"sha256\":\"$(sha256sum lean-pkg-controls.yaml | cut -d' ' -f1)\",\"controls\":$n,\"toolchain\":$(ctl_json_str "$(cat lean-toolchain 2>/dev/null)")}"
    cat "$out"
    echo "ctl-done: {\"v\":1,\"ran\":$n,\"passed\":$ok,\"failed\":$((n - ok)),\"seconds\":$(awk -v a="$tstart" -v b="$tend" 'BEGIN { printf "%.1f", b - a }')}"
  } >>"$1"
}
echo "pre-manifest-sha256 $(sha256sum lake-manifest.json | cut -d' ' -f1)"
rm -rf .lake/build
{
  echo "commit: $(git rev-parse HEAD)"
  echo "lean-toolchain: $(cat lean-toolchain)"
  echo "checker: verify.sh (lake build $MODULES; #print axioms in Audit.lean; CheckFidelity.lean)"
  echo "lean-pkg-build: begin"
} >"$LOG"
lake build $MODULES >>"$LOG" 2>&1
echo "lean-pkg-build: end" >>"$LOG"
lake env lean Audit.lean >>"$LOG" 2>&1
# The copies of the definitions and statements in the comparator files, compared with the library by Lean.
# The Challenge has a sorry by design, so its build goes to a side log and only the comparison to LOG.
SIDE="$(dirname "$LOG")/comparator-files-build.log"
lake build Challenge Solution >"$SIDE" 2>&1
lake env lean --run scripts/comparator/CheckFidelity.lean >>"$LOG" 2>&1
ca_dir=$(mktemp -d)
claim_axioms_run "$LOG" "$ca_dir" "$(lake env printenv LEAN_PATH)"
hypotheses_run "$LOG" "$ca_dir/hyp-probe" "$(lake env printenv LEAN_PATH)" "$(dirname "$LOG")/hyp-challenge-build.log"
controls_run "$LOG" "$ca_dir/controls" "$(lake env printenv LEAN_PATH)"
rm -rf "$ca_dir"
sorry=$(grep -c -E "declaration uses ['\`]sorry['\`]" "$LOG" || true)
axioms=$(tr '\n' ' ' <"$LOG" | grep -o 'depends on axioms: \[[^]]*\]' | sed -e 's/^[^[]*\[//' -e 's/\]$//' \
  | tr ',' '\n' | tr -d ' ' | grep -v '^$' | sort -u | paste -sd, - || true)
{
  echo "sorry-count: $sorry"
  if [ -n "$axioms" ]; then
    echo "axioms: $axioms"
  elif grep -q 'does not depend on any axioms' "$LOG"; then
    echo "axioms: none"
  fi
  echo "generated-at: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} >>"$LOG"
# The seal: nothing may write to the log after this line.
echo "post-manifest-sha256 $(sha256sum lake-manifest.json | cut -d' ' -f1)"
echo "verify-log-sha256 $(sha256sum "$LOG" | cut -d' ' -f1)"
