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

end ArginfFingerprint

open ArginfFingerprint in
def main (args : List String) : IO UInt32 := do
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
