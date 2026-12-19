/-
Adapted from scripts/check_lean.lean in daniel-munro/leaps-in-bounds
at 3b7352a1cb1d744586404448e49373862d1bb6f6 (MIT, see lean/LeapsInBounds/LICENSE).
This version extends isProofModule to cover BookExtension.* and parallelizes
kernel replay for independent computations. The statement and axiom checks
are unchanged. Run from this project with
lake env lean -j4 --run Parallel.lean claims/2-14.json
-/
/-
Check Lean certificates against their formal statements. Called by
scripts/certificates/lean.py, from formal/, as

    lake env lean --run ../scripts/check_lean.lean <input.json>

The input is a JSON list of certificates, each with fields `id`,
`statementModule`, `statement` (the constant naming the bound, such as
`LeapsInBounds.Cage.LowerBound`), `args` (its arguments: natural numbers, or
lists of `[integer, natural number]` pairs for a `List (ℤ × ℕ)`),
`proofModule` and `theorem`. Prints a JSON object mapping the ID of each
certificate that fails to an error message.

The expected type is built directly as an expression, rather than parsed and
elaborated, so nothing in the submission (notation, macros, instances,
unification hints) can change what it means. The proof modules are loaded
without running any of their code: only their declarations are read, and the
type of each theorem is compared with the expected type by syntactic equality
or, failing that, by the kernel.

Every declaration in the proof modules is also replayed through the kernel on
top of the other imported modules, so a compiled proof module is trusted no
more than its source would be, even if it was tampered with.
-/
import Lean

open Lean

/-- Axioms a proof may depend on. Notably excludes `sorryAx` and
`Lean.ofReduceBool` (used by `native_decide`, which trusts the compiler). -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Cert where
  id : String
  statementModule : Name
  statement : Name
  args : List Expr
  proofModule : Name
  thm : Name

/-- A statement argument: a natural number, or a list of `[c, m]` pairs with
`c` an integer and `m` a natural number, as a `List (ℤ × ℕ)`. -/
def argOfJson (j : Json) : Except String Expr := do
  match j with
  | .arr pairs =>
    let pairs ← pairs.toList.mapM fun p => do
      let #[c, m] := (← p.getArr?) | throw s!"expected a pair [c, m], not {p}"
      return ((← fromJson? c : Int), (← fromJson? m : Nat))
    return toExpr pairs
  | _ => return mkNatLit (← fromJson? j)

def Cert.ofJson (j : Json) : Except String Cert := do
  let name (field : String) : Except String Name := return (← j.getObjValAs? String field).toName
  return {
    id := ← j.getObjValAs? String "id"
    statementModule := ← name "statementModule"
    statement := ← name "statement"
    args := ← (← j.getObjValAs? (List Json) "args").mapM argOfJson
    proofModule := ← name "proofModule"
    thm := ← name "theorem"
  }

/-- Check one certificate, returning an error message if it fails. -/
def check (env : Environment) (c : Cert) : IO (Option String) := do
  -- The statement must be the trusted one, not a declaration of the same name
  -- elsewhere. (Importing two declarations with the same name fails.)
  unless (env.getModuleIdxFor? c.statement).isSome &&
      env.getModuleIdxFor? c.statement == env.getModuleIdx? c.statementModule do
    return s!"{c.statement} is not declared in {c.statementModule}"
  let some info := env.find? c.thm
    | return s!"Unknown theorem {c.thm}"
  unless env.getModuleIdxFor? c.thm == env.getModuleIdx? c.proofModule do
    return s!"{c.thm} is not declared in {c.proofModule}"
  let .thmInfo val := info
    | return s!"{c.thm} is not a theorem"
  unless val.levelParams.isEmpty do
    return s!"{c.thm} has universe parameters"
  let expected := mkAppN (mkConst c.statement) c.args.toArray
  unless val.type == expected || Kernel.isDefEqGuarded env {} val.type expected do
    return s!"{c.thm} has type `{val.type}`, not `{expected}`"
  return none

/-- The constants that the declaration `c` refers to directly. -/
def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The disallowed axioms that each of `thms` depends on, for those that
depend on any. Walks the declarations directly rather than using
`collectAxioms`, which reads axiom lists stored in compiled modules, and those
come from the submission. All the theorems share one walk, which records who
uses each constant, so the theorems that reach a disallowed axiom can be found
by walking back from it. -/
def disallowedAxioms (env : Environment) (thms : List Name) : NameMap (List Name) := Id.run do
  let mut seen : NameSet := thms.foldl (·.insert ·) {}
  let mut stack := thms
  let mut users : NameMap (Array Name) := {}
  let mut disallowed : List Name := []
  while true do
    let c :: rest := stack | break
    stack := rest
    if let some (.axiomInfo _) := env.find? c then
      unless c ∈ allowedAxioms do disallowed := c :: disallowed
    for d in directDeps env c do
      users := users.insert d ((users.getD d #[]).push c)
      unless seen.contains d do
        seen := seen.insert d
        stack := d :: stack
  let thmSet : NameSet := thms.foldl (·.insert ·) {}
  let mut result : NameMap (List Name) := {}
  for ax in disallowed do
    let mut reached : NameSet := NameSet.empty.insert ax
    let mut queue := [ax]
    while true do
      let c :: rest := queue | break
      queue := rest
      if thmSet.contains c then
        result := result.insert c (ax :: result.getD c [])
      for u in users.getD c #[] do
        unless reached.contains u do
          reached := reached.insert u
          queue := u :: queue
  return result

/-- Modules whose compiled files come from the submission rather than from the
trusted build. -/
def isProofModule (module : Name) : Bool :=
  (`LeapsInBounds.Proofs).isPrefixOf module || (`BookExtension).isPrefixOf module

/-- The most expensive modules are independent computations with the same
prerequisites. Replay their common foundation once and give every computation
that checked environment. A declaration in one computation cannot rely on a
declaration from another one.

For the last stage, import the modules we have just checked and compare
every proof declaration with the originals before replaying the conclusions.
This uses the public module names for scheduling only. All three stages
submit every declaration in their group to Kernel.Environment.replay. -/
def replayProofs (env : Environment) : IO Unit := do
  let mut foundation : Std.HashMap Name ConstantInfo := {}
  let mut rows : Array (Name × Std.HashMap Name ConstantInfo) := #[]
  let mut conclusions : Std.HashMap Name ConstantInfo := {}
  let mut checkedModules := #[]
  let mut checked : Std.HashMap Name ConstantInfo := {}
  let mut trusted := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !isProofModule m then
      trusted := trusted.push { module := m : Import }
      continue
    let s := m.toString
    let family := s.startsWith "BookExtension.Moment2S14N31"
    let part := family && (s.contains "Part" || s.contains "Short")
    let last := (family && !part && !s.endsWith "Data") || s.startsWith "BookExtension.Claim"
    let mut localRows : Std.HashMap Name ConstantInfo := {}
    if !last then checkedModules := checkedModules.push { module := m : Import }
    for n in data.constNames, v in data.constants do
      if last then
        conclusions := conclusions.insert n v
      else
        checked := checked.insert n v
        if part then localRows := localRows.insert n v
        else foundation := foundation.insert n v
    if part then rows := rows.push (m, localRows)
  let base ← importModules trusted {}
  for m in base.header.moduleNames do
    if isProofModule m then throw <| IO.userError s!"Proof module in trusted base {m}"
  let start ← base.toKernelEnv.replay foundation
  IO.eprintln s!"Replayed {foundation.size} common declarations. Checking {rows.size} modules."
  let mut tasks := #[]
  for (m, ds) in rows do
    let job ← IO.asTask (do discard <| start.replay ds)
    tasks := tasks.push (m,job)
  for (m, job) in tasks, i in [:tasks.size] do
    match ← IO.wait job with
    | .error err => throw <| IO.userError s!"Kernel replay failed in {m} with {err}"
    | .ok _ =>
      if (i+1) % 25 == 0 || i + 1 == tasks.size then
        IO.eprintln s!"Replayed {i+1} of {tasks.size} independent modules."
  let ready ← importModules (trusted ++ checkedModules) {}
  let mut seen : NameSet := {}
  for m in ready.header.moduleNames, data in ready.header.moduleData do
    if isProofModule m then
      for n in data.constNames, v in data.constants do
        if checked[n]? != some v then
          throw <| IO.userError s!"Unexpected or changed declaration {n} in {m}"
        seen := seen.insert n
  for (n, _) in checked do
    unless seen.contains n do throw <| IO.userError s!"Missing declaration {n}"
  discard <| ready.toKernelEnv.replay conclusions
  IO.eprintln s!"Replayed {conclusions.size} remaining declarations."

/-- Check certificates with their proof modules imported together. Returns the
errors for individual certificates, or a single error if the modules can't be
imported or the kernel rejects a declaration. -/
def checkGroup (group : List Cert) : IO (Except String (List (String × Json))) := do
  let proofModules := (group.map (·.proofModule)).eraseDups
  let modules := (group.map (·.statementModule)).eraseDups ++ proofModules
  -- Fails if a proof module redeclares something in a statement module or
  -- another proof module
  let env ← try
    importModules (modules.map ({ module := · })).toArray {}
  catch e =>
    return .error s!"Could not import {modules}: {e}"
  try
    replayProofs env
  catch e =>
    return .error s!"The kernel rejected a declaration in {proofModules}: {e}"
  let mut errors : List (String × Json) := []
  let mut passed : List Cert := []
  for c in group do
    match ← check env c with
    | some err => errors := (c.id, toJson err) :: errors
    | none => passed := c :: passed
  let disallowed := disallowedAxioms env (passed.map (·.thm))
  for c in passed do
    if let some axioms := disallowed.get? c.thm then
      errors := (c.id, toJson s!"Proof uses disallowed axioms: {axioms}") :: errors
  return .ok errors

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| .userError "usage: check_lean.lean <input.json>"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let certs ← IO.ofExcept <| json.getArr? >>= (·.toList.mapM Cert.ofJson)
  initSearchPath (← findSysroot)
  -- Importing every module once is fastest. If that fails, check one proof
  -- module at a time to find which one is to blame.
  let mut errors : List (String × Json) := []
  match ← checkGroup certs with
  | .ok errs => errors := errs
  | .error _ =>
    for proofModule in (certs.map (·.proofModule)).eraseDups do
      let group := certs.filter (·.proofModule == proofModule)
      match ← checkGroup group with
      | .ok errs => errors := errs ++ errors
      | .error e => errors := group.map (·.id, toJson e) ++ errors
  IO.println (Json.mkObj errors).compress
  return 0
