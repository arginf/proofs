import Lean
open Lean Meta

/-!
Atomic, composed or mixed: the logical spine of each statement's elaborated term.

Usage (after `lake build`): `lake env lean --run tools/lean/Spine.lean <hash> ...`.
Called by `tools/spine.py`; see that module (and composition design §2) for the rule.

From the root of `Theorems.«hash».statement`, the spine goes through `And`, `Or`, `Iff`, `Xor`,
`Not`, `Ne`, implications and `∃` over a Prop, `ite`/`dite` with a Prop result, and `∀`/`∃` over
a type, without unfolding any other definition. A spine node is closed if it mentions no variable
bound above it. Then:

- atomic: the root is a leaf or a binder, and no proper spine node is closed;
- composed: the root is a connective and every path down it reaches a reference
  `Theorems.«h».statement` through connectives only;
- mixed: everything else, with the closed pieces to pull out.

Prints one JSON line per hash: `{"hash", "class", "formula", "pieces": [{"path", "kind", "text"}]}`.
Modules are loaded the way `leanchecker` loads them: no initializers, no environment extensions.
-/

namespace ArginfSpine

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
  text : String
  children : Array Node
deriving Inhabited

def maxDepth : Nat := 2000

/-- `Theorems.«h».statement` ↦ `h`. -/
def refHash? : Name → Option String
  | .str (.str (.str .anonymous "Theorems") h) "statement" => some h
  | _ => none

def showE (e : Expr) : MetaM String := do
  let s ← try pure (toString (← ppExpr e)) catch _ => pure (toString e)
  let s := (s.replace "\n" " ").replace "\r" " " |>.replace "\t" " "
  return if s.length > 300 then (s.take 300).toString ++ "…" else s

partial def walk (e : Expr) (path : String) (depth : Nat) : MetaM Node := do
  if depth > maxDepth then throwError "the statement nests too deeply"
  let e := e.consumeMData
  let closed := !e.hasFVar && !e.hasLooseBVars
  let mk (k : Kind) (label : String) (cs : Array Node) : MetaM Node := do
    return { kind := k, label, closed, path, text := (← showE e), children := cs }
  let sub (i : Nat) (x : Expr) : MetaM Node := walk x s!"{path}.{i}" (depth + 1)
  -- A branch of `dite` or the body of `∃`: a lambda, walked under a local for its binder.
  let underLam (i : Nat) (l : Expr) : MetaM Node := do
    match l.consumeMData with
    | .lam bn d body bi => withLocalDecl bn bi d fun x => sub i (body.instantiate1 x)
    | other => sub i other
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
      else if n == ``ite && args.size == 5 && args[0]!.isProp then
        mk .conn "ite" #[← sub 0 args[1]!, ← sub 1 args[3]!, ← sub 2 args[4]!]
      else if n == ``dite && args.size == 5 && args[0]!.isProp then
        mk .conn "ite" #[← sub 0 args[1]!, ← underLam 1 args[3]!, ← underLam 2 args[4]!]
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

def report (h : String) (root : Node) : Json :=
  let (c, ps, f) := classify root
  Json.mkObj [
    ("hash", Json.str h),
    ("class", Json.str c),
    ("formula", match f with | some s => Json.str s | none => Json.null),
    ("pieces", Json.arr (ps.map fun p => Json.mkObj [
      ("path", Json.str p.path), ("kind", Json.str p.kind.str), ("text", Json.str p.text)]))]

def runOn (h : String) : MetaM Json := do
  let n := Name.mkSimple "Theorems" |>.str h |>.str "statement"
  let some c := (← getEnv).find? n | throwError "{n} not found"
  let some v := c.value? | throwError "{n} has no value"
  return report h (← walk v "" 0)

def isHash (s : String) : Bool :=
  s.length == 20 && s.all fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f')

end ArginfSpine

open ArginfSpine in
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: Spine.lean <20-digit statement hash> ..."
    return 2
  for h in args do
    unless isHash h do
      IO.eprintln s!"not a 20-digit statement hash: {h.take 40}"
      return 2
  initSearchPath (← findSysroot)
  let mods := args.toArray.map fun h =>
    { module := Name.mkSimple "Theorems" |>.str (h.take 2).toString |>.str h |>.str "Statement" : Import }
  let env ← importModules mods {} (trustLevel := 0)
  let out ← IO.getStdout
  for h in args do
    let ctx : Core.Context := { fileName := "<spine>", fileMap := default, maxHeartbeats := 0 }
    let st : Core.State := { env }
    try
      let (j, _) ← ((runOn h).run' {} {}).toIO ctx st
      out.putStrLn j.compress
    catch e =>
      IO.eprintln s!"{h}: {e}"
      return 1
  return 0
