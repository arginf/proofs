/-!
The importer's extractor: every constant an upstream target depends on, and which of its
theorems can become arginf statements.

Not run by itself: `python3 -m tools.importer extractor` prints Spine.lean's walker (everything
before its `main`) followed by this file, so the atomic/composed rule has one source. Run the
result inside the upstream project, after `lake build <root>`:

    lake env lean --run Run.lean <root module> <target decl> <modules out>

It imports the root module once to list upstream's modules, then imports each of them with
`importAll` (private proof bodies visible) and with environment extensions loaded (classes,
instances and notation, so statement text can be elaborated back). It writes the module list (one per line) and
prints one JSON line per constant in the target's closure over upstream constants (fields in
`tools/importer.py`, `Decl`), each with `deps` (the upstream constants its type and value use)
and, when Lean recorded one, `range` (the lines of the command declaring it). Theorems get `as`: `direct` (the type mentions only Lean, Mathlib
and the other base libraries), `unfolded` (it does after delta-expanding upstream definitions,
below `UNFOLD_CAP` nodes) or `inside`; the first two also get `class` and, when it reprints,
`statement`: the type pretty-printed with full names, binder types, numeral types and proofs
on one line, kept only if it elaborates back to a definitionally equal term here. Universe parameters are specialised to 0, as seeded statements are.

This runs in the import workflow's untrusted job: everything it prints is checked again by
`tools/importer.py` (`parse_extract`, `statement_ok`) and by CI on the draft PR.
-/

namespace ArginfImport

/-- Modules that count as ours to rely on: Lean core, Mathlib and its dependencies, CSLib. -/
def basePrefixes : List String :=
  ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
   "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cslib", "Cli"]

def isBaseModule (m : Name) : Bool :=
  basePrefixes.any fun p => m.getRoot.toString == p

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

def isLib (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => !isBaseModule m
  | none => false

def exprSize (e : Expr) (cap : Nat) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    if acc ≥ cap then acc else
    match e with
    | .app f a => go a (go f (acc + 1))
    | .lam _ t b _ | .forallE _ t b _ => go b (go t (acc + 1))
    | .letE _ t v b _ => go b (go v (go t (acc + 1)))
    | .mdata _ b | .proj _ _ b => go b (acc + 1)
    | _ => acc + 1
  go e 0

def libConsts (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter (isLib env)

def UNFOLD_CAP : Nat := 20000

def classOf (ty : Expr) : MetaM String := do
  try
    let root ← ArginfSpine.walk ty "" 0
    let (c, _, _) := ArginfSpine.classify root
    return c
  catch _ => return "error"

/-- Printing options for statement text. -/
def ppOptions : Options :=
  ({} : Options)
    |>.setBool `pp.fullNames true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.piBinderTypes true
    |>.setBool `pp.numericTypes true
    |>.setBool `pp.proofs true
    |>.setBool `pp.deepTerms true

/-- Run `x` with these options and a heartbeat budget, on the current environment. -/
def withOpts {α : Type} (o : Options) (x : MetaM α) : MetaM α := do
  let env ← getEnv
  -- Heartbeats count from process start: the budget starts now.
  let ctx : Core.Context :=
    { fileName := "<extract>", fileMap := default, options := o,
      maxHeartbeats := 200000000, initHeartbeats := ← IO.getNumHeartbeats }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  return a

/-- Whether `s` elaborates, on its own with nothing opened (as a Statement.lean body), to a term
definitionally equal to `ty`. -/
def roundTrips (s : String) (ty : Expr) : MetaM (Except String Unit) := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .error msg => return .error s!"parse: {msg}"
  | .ok stx =>
    try
      let e ← Elab.Term.TermElabM.run' do
        let e ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let msgs ← (← Core.getMessageLog).toList.mapM fun m => m.toString
      if e.hasSorry then return .error s!"sorry: {msgs.take 2}"
      if e.hasExprMVar then return .error s!"expr mvar: {(← ppExpr e).pretty 200}"
      if e.hasLevelMVar then return .error "level mvar"
      if e.hasFVar then return .error "fvar"
      if ← isDefEq e ty then return .ok () else return .error "not defeq"
    catch err => return .error s!"elab: {← err.toMessageData.toString}"

/-- The type as statement text: the first printing (plain, then with the round-trip analyzer,
then fully explicit) that is one clean line and elaborates back to the same term. Why each
printing was refused goes to stderr. -/
def statementText (n : Name) (ty : Expr) : MetaM (Option String) := do
  if ty.hasLevelParam || ty.hasMVar || ty.hasFVar then return none
  let bad := ["✝", "⋯", "?", "sorry", "_hyg", "\"", "`", "--", "/-"]
  let mut i := 0
  for o in [ppOptions, ppOptions.setBool `pp.analyze true, ppOptions.setBool `pp.explicit true] do
    i := i + 1
    let why : Except String Unit ← try
        let fmt ← withOpts o (ppExpr ty)
        let s := (fmt.pretty 1000000).replace "\n" " "
        if s.length > 20000 then pure (.error "too long")
        else if let some b := bad.find? (fun b => (s.splitOn b).length > 1) then
          pure (.error s!"contains {b}")
        else match ← withOpts {} (roundTrips s ty) with
          | .ok () => return some s
          | .error e => pure (Except.error e)
      catch err => pure (.error s!"print: {← err.toMessageData.toString}")
    if let .error e := why then
      IO.eprintln s!"| statement {n} printing {i}: {(e.replace "\n" " ").take 240}"
  return none

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"

def theoremFields (env : Environment) (n : Name) (ci : ConstantInfo) :
    MetaM (List (String × Json)) := do
  let ty := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => Level.zero)
  let lc := libConsts env ty
  let line ← try
      pure ((← findDeclarationRanges? n).map fun r => toJson r.range.pos.line)
    catch _ => pure none
  let lineField := match line with | some l => [("line", l)] | none => []
  let place (as : String) (e : Expr) : MetaM (List (String × Json)) := do
    let c ← classOf e
    let txt ← statementText n e
    let t := match txt with | some s => [("statement", Json.str s)] | none => []
    return [("as", Json.str as), ("class", Json.str c)] ++ t
  let fields := [("typeLibConsts", toJson lc.size)] ++ lineField
  if lc.isEmpty then
    return fields ++ (← place "direct" ty)
  let unfolded ← try some <$> Meta.deltaExpand ty (isLib env) catch _ => pure none
  match unfolded with
  | some u =>
    let left := libConsts env u
    let sz := exprSize u UNFOLD_CAP
    let fields := fields ++ [("unfoldedSize", toJson sz), ("unfoldedLibConsts", toJson left.size)]
    if left.isEmpty && sz < UNFOLD_CAP then
      return fields ++ (← place "unfolded" u)
    return fields ++ [("as", Json.str "inside")]
  | none => return fields ++ [("as", Json.str "inside")]

/-- The constants `n`'s type and value use (opaque values included), deduplicated, in
first-seen order. Not filtered to the library: callers keep the names they walk. -/
def declDeps (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let all := ci.type.getUsedConstants ++
    (ci.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[])
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  for d in all do
    unless seen.contains d do
      seen := seen.insert d
      out := out.push d
  return out

/-- The 1-based, inclusive lines of the command that declares `n` (`range`, not
`selectionRange`), if Lean recorded them. Auxiliary constants usually have none. -/
def declRange (n : Name) : MetaM (Option (Nat × Nat)) := do
  try
    return (← findDeclarationRanges? n).map fun r => (r.range.pos.line, r.range.endPos.line)
  catch _ => return none

def run (target : Name) : MetaM Unit := do
  let env ← getEnv
  unless env.contains target do throwError "the target {target} is not in the environment"
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut todo : Array Name := #[target]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    order := order.push n
    let some ci := env.find? n | continue
    let deps := ci.type.getUsedConstants ++
      (ci.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[])
    for d in deps do
      if isLib env d && !seen.contains d then todo := todo.push d
  let mut users : Std.HashMap Name (Array Name) := {}
  for n in order do
    let some ci := env.find? n | continue
    for d in (ci.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[]) do
      if seen.contains d then users := users.insert d ((users.getD d #[]).push n)
  for n in order do
    let some ci := env.find? n | continue
    let kind := kindOf ci
    let internal := n.isInternalDetail
    let us := users.getD n #[]
    let crossUsers := us.filter fun u => moduleOf env u != moduleOf env n
    let mut fields : List (String × Json) := [
      ("name", Json.str n.toString), ("kind", Json.str kind),
      ("module", Json.str ((moduleOf env n).map toString |>.getD "?")),
      ("internal", Json.bool internal), ("users", toJson us.size),
      ("crossModuleUsers", toJson crossUsers.size),
      ("typeSize", toJson (exprSize ci.type UNFOLD_CAP)),
      ("deps", toJson ((declDeps env n).filter (seen.contains ·) |>.map toString))]
    if let some (a, b) ← declRange n then
      fields := fields ++ [("range", toJson #[a, b])]
    if kind == "theorem" && !internal then
      fields := fields ++ (← theoremFields env n ci)
    IO.println (Json.mkObj fields).compress

end ArginfImport

unsafe def main (args : List String) : IO UInt32 := do
  let [root, target, modsOut] := args
    | IO.eprintln "usage: Run.lean <root module> <target decl> <modules out>"; return 2
  initSearchPath (← findSysroot)
  let first ← importModules #[{ module := root.toName }] {} (trustLevel := 1024)
  let mods := first.header.moduleNames.filter fun m => !ArginfImport.isBaseModule m
  IO.FS.writeFile modsOut (String.intercalate "\n" (mods.toList.map toString) ++ "\n")
  let imports := mods.map fun m => ({ module := m, importAll := true } : Import)
  -- Elaborating statement text needs Mathlib's classes, instances and notation: load the
  -- environment extensions and run initializers (this job already runs upstream's build).
  enableInitializersExecution
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<extract>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env }
  try
    let ((), _) ← ((ArginfImport.run target.toName).run' {} {}).toIO ctx st
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
  return 0
