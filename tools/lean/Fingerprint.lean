import Lean
open Lean

/-!
Canonical serialization of each statement's elaborated term, for the same-term duplicate check.

Usage (after `lake build`): `lake env lean --run tools/lean/Fingerprint.lean <hash> ...`.
Called by `tools/fingerprint.py`; see that module for what the bytes are used for.

For each 20-digit statement hash, prints `<hash> <byte length>\n` and then that many bytes:
the serialization of `Theorems.«hash».statement`'s value. `tools/fingerprint.py` hashes it.

The serialization is a post-order list of distinct subterms (shared subterms are written once
and referred to by number), so its size is linear in the term's DAG. Binder names, binder info,
`mdata` and `let` dependency flags are left out; universe parameters are written by position;
constants in the statement's own namespace (auxiliary `match_` definitions and the like) are
written by their suffix and serialized after the main term. Everything else is written in full,
with every string length-prefixed, so different terms give different bytes.

Modules are loaded the way `leanchecker` loads them: no initializers, no environment extensions.
-/

namespace ArginfFingerprint

structure S where
  ids : Std.HashMap Expr Nat := {}
  next : Nat := 0
  out : String := ""
  aux : Array Name := #[]
  auxSeen : NameSet := {}

abbrev M := ReaderT (Name × List Name) (StateT S (Except String))

def str (s : String) : String := s!"{s.utf8ByteSize}:{s}"

def nameStr : Name → String
  | .anonymous => "_"
  | .str p s => nameStr p ++ "." ++ str s
  | .num p n => nameStr p ++ "#" ++ toString n

def emit (line : String) : M Nat := do
  let s ← get
  set { s with out := s.out ++ line ++ "\n", next := s.next + 1 }
  return s.next

def level (ps : List Name) : Level → Except String String
  | .zero => pure "0"
  | .succ l => return s!"(s {← level ps l})"
  | .max a b => return s!"(m {← level ps a} {← level ps b})"
  | .imax a b => return s!"(i {← level ps a} {← level ps b})"
  | .param n => match ps.idxOf? n with
    | some i => pure s!"(p {i})"
    | none => throw s!"unknown universe parameter {n}"
  | .mvar _ => throw "universe metavariable"

def lvl (l : Level) : M String := do
  let (_, ps) ← read
  match level ps l with
  | .ok s => pure s
  | .error e => throw e

def constRef (n : Name) : M String := do
  let (ns, _) ← read
  if ns.isPrefixOf n && n != ns then
    let suffix := n.replacePrefix ns .anonymous
    let s ← get
    unless s.auxSeen.contains n do
      set { s with aux := s.aux.push n, auxSeen := s.auxSeen.insert n }
    return "X " ++ nameStr suffix
  return "C " ++ nameStr n

partial def go (e : Expr) : M Nat := do
  if let some i := (← get).ids[e]? then return i
  let i ← match e with
    | .bvar k => emit s!"B {k}"
    | .sort l => do emit s!"S {← lvl l}"
    | .const n ls => do
      let r ← constRef n
      let us ← ls.mapM lvl
      emit s!"{r} [{" ".intercalate us}]"
    | .app f a => do let f ← go f; let a ← go a; emit s!"A {f} {a}"
    | .lam _ t b _ => do let t ← go t; let b ← go b; emit s!"L {t} {b}"
    | .forallE _ t b _ => do let t ← go t; let b ← go b; emit s!"P {t} {b}"
    | .letE _ t v b _ => do let t ← go t; let v ← go v; let b ← go b; emit s!"E {t} {v} {b}"
    | .lit (.natVal n) => emit s!"N {n}"
    | .lit (.strVal s) => emit s!"T {str s}"
    | .mdata _ x => go x
    | .proj s k x => do let x ← go x; emit s!"J {nameStr s} {k} {x}"
    | .fvar _ => throw "free variable in a closed term"
    | .mvar _ => throw "metavariable in a closed term"
  modify fun s => { s with ids := s.ids.insert e i }
  return i

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Serialize one constant (type, and value if it has one) under its own universe names. -/
def constant (ns : Name) (c : ConstantInfo) : StateT S (Except String) Unit := do
  -- Subterms are shared within one constant only: universe parameters are written by position,
  -- so the same subterm can serialize differently under another constant's parameter list.
  modify fun s => { s with ids := {} }
  let body : M Unit := do
    let t ← go c.type
    let v ← match c.value? (allowOpaque := true) with
      | some v => go v
      | none => pure t
    discard <| emit s!"K {kind c} {c.levelParams.length} {t} {v}"
  body.run (ns, c.levelParams)

def serialize (env : Environment) (h : String) : Except String String := do
  let ns := Name.mkSimple "Theorems" |>.str h
  let main := ns.str "statement"
  let some c := env.find? main | throw s!"{main} not found"
  let rec loop (fuel : Nat) (i : Nat) : StateT S (Except String) Unit := do
    match fuel with
    | 0 => throw "too many auxiliary definitions"
    | fuel + 1 =>
      let s ← get
      if h : i < s.aux.size then
        let n := s.aux[i]
        let some a := env.find? n | throw s!"{n} not found"
        modify fun s => { s with out := s.out ++ s!"@ {nameStr (n.replacePrefix ns .anonymous)}\n" }
        constant ns a
        loop fuel (i + 1)
  let ((), s) ← (do constant ns c; loop 1000 0 : StateT S (Except String) Unit).run {}
  return s.out

def isHash (s : String) : Bool :=
  s.length == 20 && s.all fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f')

/-! Claims (`--claims <hash>/<attempt> ...`, read by `tools/reuse.py`): what an attempt proves
along the way. A claim is the type of a theorem the attempt's module declares, or the type of a
`have` (a non-dependent `let`) inside its value, when that type is closed (no loose bound
variables, free variables, metavariables or universe parameters). Each is serialized as the
value of a `def statement : Prop`, so its bytes equal a catalog statement's exactly when Lean
elaborated both to the same term (statements with auxiliary definitions never match). For each,
prints `<hash>/<attempt> <uses> <ref> <name length> <term length>\n<name><term>`: `uses` lists
the statements whose `Attempt_*.proof` the claim's proof mentions (or `-`), `ref` the statement
the claim is if its type is exactly `Theorems.«x».statement` (or `-`). -/

def closed (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam

/-- `Theorems.«x».statement` gives `x`. -/
def statementOf : Name → Option String
  | .str (.str (.str .anonymous "Theorems") x) "statement" => if isHash x then some x else none
  | _ => none

/-- `Theorems.«x».Attempt_<a>.proof` gives `x`. -/
def proofOf : Name → Option String
  | .str (.str (.str (.str .anonymous "Theorems") x) a) "proof" =>
    if isHash x && a.startsWith "Attempt_" then some x else none
  | _ => none

/-- Closed `have` types in `e`, each with the value proving it. Shared subterms are visited once. -/
partial def haves (e : Expr) : StateM (Std.HashSet Expr × Array (Expr × Expr)) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, acc) => (seen.insert e, acc)
  match e with
  | .letE _ t v b nondep =>
    if nondep && closed t then modify fun (seen, acc) => (seen, acc.push (t, v))
    haves t; haves v; haves b
  | .app f a => haves f; haves a
  | .lam _ t b _ | .forallE _ t b _ => haves t; haves b
  | .mdata _ x | .proj _ _ x => haves x
  | _ => pure ()

def claimNs : Name := Name.mkSimple "_arginf_claim_"

/-- The bytes a catalog statement whose value is `t` would serialize to. -/
def claimBytes (t : Expr) : Except String String := do
  let c := ConstantInfo.defnInfo
    { name := claimNs.str "statement", levelParams := [], type := .sort .zero, value := t,
      hints := .abbrev, safety := .safe, all := [] }
  let ((), s) ← (constant claimNs c : StateT S (Except String) Unit).run {}
  return s.out

def attemptModule (h a : String) : Name :=
  Name.mkSimple "Theorems" |>.str (h.take 2).toString |>.str h |>.str "attempts"
    |>.str (a.take 2).toString |>.str a |>.str "Attempt"

def csv (xs : Array String) : String :=
  if xs.isEmpty then "-" else ",".intercalate (xs.qsort (· < ·)).toList

/-- The statements whose proofs `v` uses, directly or through the module's own constants
(a local lemma that wraps an imported proof counts as using it). -/
def usesOf (own : Std.HashMap Name ConstantInfo) (v : Expr) : Array String := Id.run do
  let mut todo := v.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some x := proofOf n then
        unless out.contains x do out := out.push x
      if let some c := own[n]? then
        todo := c.getUsedConstantsAsSet.toList ++ todo
  return out

def claims (env : Environment) (h a : String) : Except String (Array String) := do
  let some idx := env.getModuleIdx? (attemptModule h a) | throw s!"{h}/{a}: module not loaded"
  let some data := env.header.moduleData[idx]? | throw s!"{h}/{a}: no module data"
  let own : Std.HashMap Name ConstantInfo :=
    data.constants.foldl (fun m c => m.insert c.name c) {}
  let mut out := #[]
  for c in data.constants do
    let .thmInfo t := c | continue
    let mut found : Array (Expr × Expr) := #[]
    if t.levelParams.isEmpty && closed t.type then found := found.push (t.type, t.value)
    let ((), (_, inner)) := (haves t.value).run ({}, #[])
    for (ty, v) in found ++ inner do
      let uses := usesOf own v
      let ref := match ty with
        | .const n [] => (statementOf n).getD "-"
        | _ => "-"
      let body ← match claimBytes ty with
        | .ok b => pure b
        | .error _ => continue
      let name := toString c.name
      out := out.push
        s!"{h}/{a} {csv uses} {ref} {name.utf8ByteSize} {body.utf8ByteSize}\n{name}{body}"
  return out

end ArginfFingerprint

open ArginfFingerprint in
def claimsMain (specs : List String) : IO UInt32 := do
  let mut pairs : Array (String × String) := #[]
  for spec in specs do
    match spec.splitOn "/" with
    | [h, a] =>
      unless isHash h && isHash a do
        IO.eprintln s!"not <statement>/<attempt> hashes: {spec.take 60}"
        return 2
      pairs := pairs.push (h, a)
    | _ =>
      IO.eprintln s!"not <statement>/<attempt> hashes: {spec.take 60}"
      return 2
  initSearchPath (← findSysroot)
  let mods := pairs.map fun (h, a) => { module := attemptModule h a : Import }
  let env ← importModules mods {} (trustLevel := 0)
  let out ← IO.getStdout
  for (h, a) in pairs do
    match claims env h a with
    | .ok rs => for r in rs do out.putStr r
    | .error e =>
      IO.eprintln e
      return 1
  return 0

open ArginfFingerprint in
def main (args : List String) : IO UInt32 := do
  if args.head? == some "--claims" then return ← claimsMain args.tail
  if args.isEmpty then
    IO.eprintln "usage: Fingerprint.lean <20-digit statement hash> ..."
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
    match serialize env h with
    | .ok s =>
      out.putStr s!"{h} {s.utf8ByteSize}\n"
      out.putStr s
    | .error e =>
      IO.eprintln s!"{h}: {e}"
      return 1
  return 0
