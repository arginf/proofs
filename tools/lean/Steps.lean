/-!
The step extractor for promotions: every declaration and every `have` step of one attempt file,
with source positions, each step's type closed over the hypotheses it uses, and that type as
statement text.

Not run by itself: `promote.steps_source` prints Spine.lean's walker (before its `main`),
Extract.lean without its `main` (for `statementText`, the importer's round trip), then this file,
as one program. Run it where the attempt's imports are built:

    lean --run Run.lean <Attempt.lean> <module name> <attempt namespace>

It elaborates the file with info trees on (the file already compiled in CI; its imports are
Mathlib and catalog modules only, and the allowlist keeps `initialize`, macros and `elab` out of
it), then prints one JSON line per declaration (`kind: "decl"`) and per step (`kind: "step"`).
Fields are `tools/promote.py`'s `OwnDecl` and `Step`; positions are Lean's (1-based line,
0-based codepoint column). Everything it prints is read again strictly by `promote.parse_extract`,
and every file a promotion writes goes through CI like any other.
-/

namespace ArginfSteps

open Lean Elab Meta

/-- A name as `promote.py` passes it: dotted, components may be «quoted». -/
def nameOf (s : String) : Name :=
  (Syntax.decodeNameLit ("`" ++ s)).getD s.toName

/-- A position as `[line, column]`. -/
def posJson (fm : FileMap) (p : String.Pos.Raw) : List Json :=
  let q := fm.toPosition p
  [toJson q.line, toJson q.column]

def spanJson (fm : FileMap) (a b : String.Pos.Raw) : Json :=
  Json.arr (posJson fm a ++ posJson fm b).toArray

structure Ctx where
  env : Environment
  fm : FileMap
  input : String
  ns : Name
  libImports : Array Name
  trees : Array InfoTree

/-- The file's own declarations that a person wrote (no auxiliary or generated constants). -/
def ownDecls (env : Environment) : MetaM (Array Name) := do
  let mut out := #[]
  for (n, ci) in env.constants.map₂.toList do
    if n.isInternalDetail then continue
    match ci with
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => continue
    | _ => pure ()
    if env.isProjectionFn n then continue
    if (← findDeclarationRanges? n).isNone then continue
    out := out.push n
  return out.qsort (fun a b => a.toString < b.toString)

def relName (ns : Name) (n : Name) : Name :=
  if ns.isPrefixOf n && n != ns then n.replacePrefix ns .anonymous else n

def declKind (env : Environment) (n : Name) : MetaM String := do
  match env.find? n with
  | some (.thmInfo _) => return "theorem"
  | some (.inductInfo _) => return if isStructure env n then "structure" else "inductive"
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    return if ← isInstance n then "instance" else "def"
  | _ => return "other"

/-- Every node of `stx` with a source range, outermost first. -/
partial def nodes (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  let acc := if stx.getRange?.isSome then acc.push stx else acc
  stx.getArgs.foldl (fun a s => nodes s a) acc

def rangeIn (s : Syntax) (a b : String.Pos.Raw) : Bool :=
  match s.getRange? with
  | some r => a ≤ r.start && r.stop ≤ b
  | none => false

/-- The command whose range contains `[a, b)`. -/
def commandAt (ctx : Ctx) (a b : String.Pos.Raw) : Option Syntax := Id.run do
  for t in ctx.trees do
    match t with
    | .context _ (.node (.ofCommandInfo ci) _) =>
      if let some r := ci.stx.getRange? then
        if r.start ≤ a && b ≤ r.stop then return some ci.stx
    | _ => pure ()
  return none

/-- Every elaborated term and tactic in the trees, with its context. -/
partial def collect (t : InfoTree) (ctx? : Option ContextInfo := none)
    (acc : Array (ContextInfo × Info) := #[]) : Array (ContextInfo × Info) :=
  match t with
  | .context pci t' => collect t' (pci.mergeIntoOuter? ctx?) acc
  | .node i cs =>
    let acc := match i, ctx? with
      | .ofTermInfo _, some c | .ofTacticInfo _, some c => acc.push (c, i)
      | _, _ => acc
    cs.foldl (fun a t => collect t ctx? a) acc
  | .hole _ => acc

def allInfos (ctx : Ctx) : Array (ContextInfo × Info) :=
  ctx.trees.foldl (fun a t => collect t none a) #[]

def termInfosOf (infos : Array (ContextInfo × Info)) : Array (ContextInfo × TermInfo) :=
  infos.filterMap fun
    | (c, .ofTermInfo ti) => some (c, ti)
    | _ => none

/-- The free variables of `e`, first occurrence first. -/
partial def fvarsOf (e : Expr) (acc : Array FVarId := #[]) : Array FVarId :=
  if !e.hasFVar then acc else
  match e with
  | .fvar f => if acc.contains f then acc else acc.push f
  | .app f a => fvarsOf a (fvarsOf f acc)
  | .lam _ t b _ | .forallE _ t b _ => fvarsOf b (fvarsOf t acc)
  | .letE _ t v b _ => fvarsOf b (fvarsOf v (fvarsOf t acc))
  | .mdata _ b | .proj _ _ b => fvarsOf b acc
  | _ => acc

def isSorryNode (s : Syntax) : Bool :=
  s.isOfKind ``Lean.Parser.Term.sorry || s.isOfKind ``Lean.Parser.Tactic.tacticSorry ||
    s.isOfKind ``Lean.Parser.Tactic.tacticAdmit

/-- A reference to one of the file's own declarations: target, its identifier's range, `@`. -/
structure RefAt where
  target : Name
  start : String.Pos.Raw
  stop : String.Pos.Raw
  explicit : Bool

def refsOf (ctx : Ctx) (own : Array Name) (infos : Array (ContextInfo × TermInfo)) :
    Array RefAt := Id.run do
  let mut out : Array RefAt := #[]
  for (_, ti) in infos do
    let some c := ti.expr.getAppFn.constName? | continue
    unless own.contains c do continue
    unless ti.stx.isIdent do continue
    let some r := ti.stx.getRange? | continue
    -- Only a name written as the declaration's name (or a qualified form of it): never dot
    -- notation `x.foo`, whose text names something else.
    let written := ti.stx.getId.components
    let full := c.components
    unless written.length ≤ full.length && full.drop (full.length - written.length) == written do
      continue
    if out.any (fun x => x.start == r.start) then continue
    let explicit := r.start.byteIdx > 0 &&
      (String.Pos.Raw.get ctx.input ⟨r.start.byteIdx - 1⟩) == '@'
    out := out.push { target := c, start := r.start, stop := r.stop, explicit }
  return out

/-- Where a step's goal was elaborated: its context, local context, type and proof term (the
proof may still hold metavariables). -/
structure Found where
  ci : ContextInfo
  lctx : LocalContext
  type : Expr
  proof : Expr

/-- A term proof: the outermost term info whose syntax is exactly `proof`. A `by` block has no
term info of its own: its outermost tactic inside `proof` gives the goal (before) and, after it
ran, the proof term assigned to that goal. -/
def infoFor (infos : Array (ContextInfo × Info)) (proof : Syntax) : Option Found := Id.run do
  let some r := proof.getRange? | return none
  for (c, i) in infos do
    if let .ofTermInfo ti := i then
      if let some r' := ti.stx.getRange? then
        if r'.start == r.start && r'.stop == r.stop then
          if let some ty := ti.expectedType? then
            return some { ci := c, lctx := ti.lctx, type := ty, proof := ti.expr }
  let mut best : Option (ContextInfo × TacticInfo × Nat) := none
  for (c, i) in infos do
    if let .ofTacticInfo ti := i then
      if let some r' := ti.stx.getRange? then
        if r.start ≤ r'.start && r'.stop ≤ r.stop then
          let size := r'.stop.byteIdx - r'.start.byteIdx
          if best.all (fun (_, _, s) => size > s) then best := some (c, ti, size)
  let some (c, ti, _) := best | return none
  let some g := ti.goalsBefore.head? | return none
  let some d := ti.mctxBefore.findDecl? g | return none
  return some { ci := { c with mctx := ti.mctxAfter }, lctx := d.lctx, type := d.type,
                proof := .mvar g }

/-- The fields a step row adds once its type is known, or a refusal. -/
def closeOver (ctx : Ctx) (own : Array Name) (f : Found) :
    IO (List (String × Json)) := do
  let refuse (code : String) : List (String × Json) :=
    [("statement", Json.null), ("binders", Json.arr #[]), ("imports", Json.arr #[]),
     ("refusal", Json.str code)]
  let work : MetaM (List (String × Json)) := do
    let v ← instantiateMVars f.proof
    let mut ty ← instantiateMVars f.type
    -- `have := t` has no stated type: the expected one is a metavariable, so take `t`'s.
    if ty.hasMVar && !v.hasExprMVar then ty ← instantiateMVars (← inferType v)
    let lctx ← getLCtx
    let mut need : Std.HashSet FVarId := {}
    let mut todo : Array FVarId := fvarsOf ty ++
      (if v.hasExprMVar then #[] else fvarsOf v)
    if v.hasExprMVar then
      -- The proof isn't fully known here: keep every hypothesis in scope (weaker, still true).
      for d in lctx do
        unless d.isImplementationDetail do todo := todo.push d.fvarId
    while h : todo.size > 0 do
      let x := todo[todo.size - 1]
      todo := todo.pop
      if need.contains x then continue
      need := need.insert x
      let some d := lctx.find? x | return refuse "round-trip"
      if d.isImplementationDetail then return refuse "unsupported"
      if d.isLet then return refuse "let"
      todo := todo ++ fvarsOf d.type
    let mut xs : Array Expr := #[]
    let mut names : Array Json := #[]
    for d in lctx do
      if need.contains d.fvarId then
        if d.userName.hasMacroScopes || d.userName.isAnonymous then return refuse "inaccessible"
        xs := xs.push d.toExpr
        names := names.push (Json.str d.userName.toString)
    let closed ← mkForallFVars xs ty
    let closed := closed.updateForallBinderInfos (xs.toList.map fun _ => some BinderInfo.default)
    if closed.hasLevelParam || closed.hasLevelMVar then return refuse "universe"
    if closed.hasMVar || closed.hasFVar then return refuse "round-trip"
    let env ← getEnv
    let consts := closed.getUsedConstants
    if consts.any own.contains then return refuse "local-def"
    let mut imports : Array Name := ctx.libImports
    for k in consts do
      if let some m := ArginfImport.moduleOf env k then
        if m.getRoot == `Theorems && !imports.contains m then imports := imports.push m
    let some text ← ArginfImport.statementText `step closed | return refuse "round-trip"
    return [("statement", Json.str text), ("binders", Json.arr names),
      ("imports", Json.arr (imports.map (Json.str ·.toString))), ("refusal", Json.null)]
  try
    f.ci.runMetaM f.lctx work
  catch _ => return refuse "round-trip"

def localRefs (ctx : Ctx) (refs : Array RefAt) (a b : String.Pos.Raw) (v : Option Expr)
    (own : Array Name) : Array Json := Id.run do
  let mut out : Array Name := #[]
  for r in refs do
    if a ≤ r.start && r.stop ≤ b && !out.contains r.target then out := out.push r.target
  if let some e := v then
    for k in e.getUsedConstants do
      if own.contains k && !out.contains k then out := out.push k
  return out.map fun n => Json.str (relName ctx.ns n).toString

/-- `have` forms (term and tactic); each holds one `letIdDecl` with the name and the proof. -/
def haveKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.have, ``Lean.Parser.Term.haveI, ``Lean.Parser.Tactic.tacticHave__,
   ``Lean.Parser.Tactic.tacticHaveI__]

/-- The `letIdDecl` of a `have` (none for pattern forms such as `have ⟨a, b⟩ := …`). -/
def haveDecl? (s : Syntax) : Option Syntax :=
  (nodes s).find? (·.isOfKind ``Lean.Parser.Term.letIdDecl)

/-- The name a `have` binds (`this` when anonymous). -/
def haveName (d : Syntax) : Name :=
  match (nodes d[0]).find? (·.isIdent) with
  | some i => if i.getId.isAnonymous then `this else i.getId.eraseMacroScopes
  | none => `this

def stepRow (ctx : Ctx) (own : Array Name) (refs : Array RefAt)
    (infos : Array (ContextInfo × Info)) (decl : Name) (name : Name) (ordinal depth : Nat)
    (whole proof : Syntax) : IO Json := do
  let some w := whole.getRange? | return Json.null
  let some p := proof.getRange? | return Json.null
  let hasSorry := (nodes proof).any isSorryNode
  let base : List (String × Json) :=
    [("kind", "step"), ("decl", Json.str (relName ctx.ns decl).toString),
     ("name", Json.str name.toString), ("ordinal", toJson ordinal), ("depth", toJson depth),
     ("span", spanJson ctx.fm w.start w.stop), ("proof", spanJson ctx.fm p.start p.stop),
     ("sorry", toJson hasSorry)]
  match infoFor infos proof with
  | none =>
    return Json.mkObj (base ++ [("statement", Json.null), ("binders", Json.arr #[]),
      ("imports", Json.arr #[]), ("local_refs", Json.arr (localRefs ctx refs p.start p.stop none own)),
      ("refusal", "no-term")])
  | some f =>
    let fields ← closeOver ctx own f
    let v ← try some <$> f.ci.runMetaM f.lctx (instantiateMVars f.proof) catch _ => pure none
    return Json.mkObj (base ++ fields ++
      [("local_refs", Json.arr (localRefs ctx refs p.start p.stop v own))])

/-- The term after `:=` in a declaration body. -/
def bodyOf (cmd : Syntax) (after : String.Pos.Raw) : Option Syntax :=
  let after? (s : Syntax) : Bool := match s.getRange? with
    | some r => decide (r.start ≥ after)
    | none => false
  match (nodes cmd).find? (fun s => s.isOfKind ``Lean.Parser.Command.declValSimple && after? s) with
  | some v => some v[1]
  | none => none

def run (ctx : Ctx) : IO Unit := do
  let ctxInfo : ContextInfo := { env := ctx.env, fileMap := ctx.fm, ngen := {} }
  let own ← ctxInfo.runMetaM {} (ownDecls ctx.env)
  let infos := allInfos ctx
  let refs := refsOf ctx own (termInfosOf infos)
  for n in own do
    let some ranges ← ctxInfo.runMetaM {} (findDeclarationRanges? n) | continue
    let a := ctx.fm.ofPosition ranges.range.pos
    let b := ctx.fm.ofPosition ranges.range.endPos
    let sa := ctx.fm.ofPosition ranges.selectionRange.pos
    let sb := ctx.fm.ofPosition ranges.selectionRange.endPos
    let mine := refs.filter fun r => a ≤ r.start && r.stop ≤ b && r.target != n
    let kind ← ctxInfo.runMetaM {} (declKind ctx.env n)
    IO.println (Json.mkObj [
      ("kind", "decl"), ("name", Json.str (relName ctx.ns n).toString),
      ("decl_kind", Json.str kind), ("name_span", spanJson ctx.fm sa sb),
      ("refs", Json.arr (mine.map fun r => Json.mkObj [
        ("target", Json.str (relName ctx.ns r.target).toString),
        ("span", spanJson ctx.fm r.start r.stop), ("explicit", toJson r.explicit)]))]).compress
    let some cmd := commandAt ctx a b | continue
    unless kind == "theorem" do continue
    let some whole := (nodes cmd).find? fun s => rangeIn s a b && s.getRange?.map (·.start == a) == some true
      | continue
    if let some body := bodyOf cmd sb then
      let row ← stepRow ctx own refs infos n (relName ctx.ns n) 0 0 whole body
      IO.println row.compress
    -- `have` steps, in source order; depth counts enclosing `have`s.
    let haves := (nodes cmd).filter fun s => haveKinds.any s.isOfKind && rangeIn s a b
    let mut ordinal := 0
    for h in haves do
      let some d := haveDecl? h | continue
      let some hr := h.getRange? | continue
      ordinal := ordinal + 1
      let depth := 1 + (haves.filter fun o => o.getRange?.any fun r =>
        r.start ≤ hr.start && hr.stop ≤ r.stop && (r.start != hr.start || r.stop != hr.stop)).size
      let row ← stepRow ctx own refs infos n (haveName d) ordinal depth h d.getArgs.back!
      IO.println row.compress

end ArginfSteps

open Lean Elab in
unsafe def main (args : List String) : IO UInt32 := do
  let [file, modName, ns] := args
    | IO.eprintln "usage: Run.lean <Attempt.lean> <module name> <attempt namespace>"; return 2
  initSearchPath (← findSysroot)
  -- Mathlib's tactics need its initializers; the file and its imports passed the allowlist.
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx (trustLevel := 1024)
    (mainModule := ArginfSteps.nameOf modName)
  let cmdState := { Command.mkState env messages {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let st := s.commandState
  if st.messages.hasErrors then
    for m in st.messages.toList do
      if m.severity == .error then IO.eprintln s!"| {(← m.toString).replace "\n" " "}"
    return 1
  let direct := (Elab.headerToImports header).map (·.module) |>.filter (·.getRoot != `Theorems)
  let direct := direct.foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]
  let ctx : ArginfSteps.Ctx :=
    { env := st.env, fm := inputCtx.fileMap, input, ns := ArginfSteps.nameOf ns,
      libImports := direct, trees := st.infoState.trees.toArray }
  ArginfSteps.run ctx
  return 0
