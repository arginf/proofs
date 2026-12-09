import Lean
open Lean Meta

namespace ArginfSpine

/-! Logical-spine walker: classifies a `Prop` term as atomic, composed or mixed.
See composition/design.md §2. Spike version. -/

inductive Kind where
  | ref | conn | binder | const | leaf
deriving BEq, Inhabited

def Kind.str : Kind → String
  | .ref => "ref" | .conn => "conn" | .binder => "binder" | .const => "const" | .leaf => "leaf"

structure Node where
  kind : Kind
  label : String
  closed : Bool
  path : String
  pp : String
  children : Array Node
deriving Inhabited

/-- `Theorems.«h».statement` ↦ `h`. -/
def refHash? : Name → Option String
  | .str (.str (.str .anonymous "Theorems") h) "statement" => some h
  | _ => none

def showE (e : Expr) : MetaM String := do
  let s ← try pure (toString (← ppExpr e)) catch _ => pure (toString e)
  let s := s.replace "\n" " "
  return if s.length > 300 then (s.take 300).toString ++ "…" else s

partial def walk (e : Expr) (path : String) : MetaM Node := do
  let e := e.consumeMData
  let closed := !e.hasFVar && !e.hasLooseBVars
  let mk (k : Kind) (label : String) (cs : Array Node) : MetaM Node := do
    return { kind := k, label, closed, path, pp := (← showE e), children := cs }
  let sub (i : Nat) (x : Expr) : MetaM Node := walk x s!"{path}.{i}"
  match e with
  | .forallE n d b bi =>
    if ← isProp d then
      let dn ← sub 0 d
      withLocalDecl n bi d fun x => do
        let bn ← sub 1 (b.instantiate1 x)
        mk .conn "implies" #[dn, bn]
    else
      withLocalDecl n bi d fun x => do
        let bn ← sub 0 (b.instantiate1 x)
        mk .binder "forall" #[bn]
  | .const n _ =>
    if let some h := refHash? n then mk .ref h #[]
    else if n == ``True then mk .const "True" #[]
    else if n == ``False then mk .const "False" #[]
    else mk .leaf "" #[]
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const n _ =>
      if n == ``And && args.size == 2 then
        mk .conn "and" #[← sub 0 args[0]!, ← sub 1 args[1]!]
      else if n == ``Or && args.size == 2 then
        mk .conn "or" #[← sub 0 args[0]!, ← sub 1 args[1]!]
      else if n == ``Iff && args.size == 2 then
        mk .conn "iff" #[← sub 0 args[0]!, ← sub 1 args[1]!]
      else if (n == Name.mkSimple "Xor'" || n == Name.mkSimple "Xor") && args.size == 2 then
        mk .conn "xor" #[← sub 0 args[0]!, ← sub 1 args[1]!]
      else if n == ``Not && args.size == 1 then
        mk .conn "not" #[← sub 0 args[0]!]
      else if n == ``Ne && args.size == 3 then
        let eq ← mkEq args[1]! args[2]!
        mk .conn "not" #[← sub 0 eq]
      else if n == ``Exists && args.size == 2 then
        let α := args[0]!
        match args[1]!.consumeMData with
        | .lam bn _ body bi =>
          if ← isProp α then
            let an ← sub 0 α
            withLocalDecl bn bi α fun x => do
              let bn' ← sub 1 (body.instantiate1 x)
              mk .conn "and" #[an, bn']
          else
            withLocalDecl bn bi α fun x => do
              let bn' ← sub 0 (body.instantiate1 x)
              mk .binder "exists" #[bn']
        | _ => mk .leaf "" #[]
      else mk .leaf "" #[]
    | _ => mk .leaf "" #[]

/-- Proper descendants that are closed, not descending into a closed one. -/
partial def maximalClosed (n : Node) (acc : Array Node) : Array Node :=
  n.children.foldl (fun acc c => if c.closed then acc.push c else maximalClosed c acc) acc

/-- Below a connective root: the first non-connective nodes that aren't references. -/
partial def nonRefParts (n : Node) (acc : Array Node) : Array Node :=
  n.children.foldl (fun acc c => match c.kind with
    | .ref => acc
    | .conn => nonRefParts c acc
    | _ => acc.push c) acc

partial def formula (n : Node) : String :=
  match n.kind with
  | .ref => s!"(ref {n.label})"
  | _ => "(" ++ n.label ++ String.join (n.children.toList.map fun c => " " ++ formula c) ++ ")"

def classify (root : Node) : String × Array Node × Option String :=
  match root.kind with
  | .leaf => ("atomic", #[], none)
  | .binder =>
    let ps := maximalClosed root #[]
    if ps.isEmpty then ("atomic", #[], none) else ("mixed", ps, none)
  | .conn =>
    let ps := nonRefParts root #[]
    if ps.isEmpty then ("composed", #[], some (formula root)) else ("mixed", ps, none)
  | .ref => ("mixed", #[root], none)
  | .const => ("mixed", #[root], none)

def report (name : String) (root : Node) : Json :=
  let (c, ps, f) := classify root
  Json.mkObj [
    ("name", Json.str name),
    ("class", Json.str c),
    ("formula", match f with | some s => Json.str s | none => Json.null),
    ("pieces", Json.arr (ps.map fun p => Json.mkObj [
      ("path", Json.str p.path), ("kind", Json.str p.kind.str), ("pp", Json.str p.pp)]))]

def runOn (n : Name) : MetaM Unit := do
  let some c := (← getEnv).find? n | throwError "not found {n}"
  let some v := c.value? | throwError "no value {n}"
  IO.println (report n.toString (← walk v "")).compress

end ArginfSpine


namespace ArginfImport

/-- Modules that count as "ours to rely on": Lean core, Mathlib and its dependencies, CSLib. -/
def basePrefixes : List String :=
  ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
   "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cslib", "Cli"]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

def isBase (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => basePrefixes.any fun p => m.getRoot.toString == p
  | none => true

def isLib (env : Environment) (n : Name) : Bool := !isBase env n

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

def classOf (ty : Expr) : MetaM (String × Nat) := do
  try
    let root ← ArginfSpine.walk ty ""
    let (c, ps, _) := ArginfSpine.classify root
    return (c, ps.size)
  catch _ => return ("error", 0)

def run (target : Name) : MetaM Unit := do
  let env ← getEnv
  -- diagnostics for the target
  match env.find? target with
  | some ci =>
    let vs := ci.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[]
    IO.eprintln s!"target kind ok; value present: {(ci.value? (allowOpaque := true)).isSome}; value consts: {vs.size}"
    for d in vs.toList.take 25 do
      IO.eprintln s!"  dep {d} module={(moduleOf env d).map toString |>.getD "none"} lib={isLib env d}"
  | none => IO.eprintln "target not found"
  -- closure over library constants, through types and values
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
    let deps := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[])
    for d in deps do
      if isLib env d && !seen.contains d then todo := todo.push d
  -- who uses whom (among library theorems), for cross-module counts
  let names := order
  let mut users : Std.HashMap Name (Array Name) := {}
  for n in names do
    let some ci := env.find? n | continue
    for d in (ci.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[]) do
      if seen.contains d then users := users.insert d ((users.getD d #[]).push n)
  let mut nThm := 0
  let mut nDef := 0
  for n in names do
    let some ci := env.find? n | continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    let internal := n.isInternalDetail
    if kind == "theorem" then nThm := nThm + 1 else nDef := nDef + 1
    let mod := (moduleOf env n).map toString |>.getD "?"
    let us := users.getD n #[]
    let crossUsers := us.filter fun u => moduleOf env u != moduleOf env n
    let mut fields : List (String × Json) := [
      ("name", Json.str n.toString), ("kind", Json.str kind), ("module", Json.str mod),
      ("internal", Json.bool internal), ("users", toJson us.size),
      ("crossModuleUsers", toJson crossUsers.size),
      ("typeSize", toJson (exprSize ci.type UNFOLD_CAP))]
    if kind == "theorem" && !internal then
      let lc := libConsts env ci.type
      fields := fields ++ [("typeLibConsts", toJson lc.size)]
      if lc.isEmpty then
        let (c, k) ← classOf ci.type
        fields := fields ++ [("as", Json.str "direct"), ("class", Json.str c), ("pieces", toJson k)]
      else
        let unfolded ← try some <$> Meta.deltaExpand ci.type (isLib env) catch _ => pure none
        match unfolded with
        | some u =>
          let left := libConsts env u
          let sz := exprSize u UNFOLD_CAP
          fields := fields ++ [("unfoldedSize", toJson sz), ("unfoldedLibConsts", toJson left.size),
            ("unfoldedLeftover", Json.arr ((left.toList.take 5).toArray.map (Json.str ∘ toString)))]
          if left.isEmpty && sz < UNFOLD_CAP then
            let (c, k) ← classOf u
            fields := fields ++ [("as", Json.str "unfolded"), ("class", Json.str c), ("pieces", toJson k)]
          else
            fields := fields ++ [("as", Json.str "inside")]
        | none => fields := fields ++ [("as", Json.str "inside")]
    IO.println (Json.mkObj fields).compress
  IO.eprintln s!"closure: {names.size} constants, {nThm} theorems, {nDef} other"

end ArginfImport

/-- `lake env lean --run Extract.lean <modules file> <target decl>` inside the upstream project.
Every library module is imported with `importAll`, so private proof bodies are visible. -/
def main (args : List String) : IO UInt32 := do
  let [modsFile, target] := args | IO.eprintln "usage: Extract <modules file> <decl>"; return 2
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines modsFile).filter (· ≠ "")
  let imports := mods.map fun m => ({ module := m.toName, importAll := true } : Import)
  let env ← importModules imports {} (trustLevel := 1024)
  let ctx : Core.Context := { fileName := "<extract>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env }
  try
    let ((), _) ← ((ArginfImport.run target.toName).run' {} {}).toIO ctx st
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
  return 0
