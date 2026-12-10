/-!
The faithfulness checker: is each seeded statement the upstream theorem it restates?

Not run by itself: `python3 -m tools.faithful plan` writes Spine.lean's walker, Extract.lean
without its `main`, then this file, as one program. Run it inside the upstream project, after
`lake build` of the listed modules:

    lake env lean --run Run.lean <targets file> <request file>

Module and declaration names come «quoted» where a part isn't an identifier (`«68»`).

It imports the modules with environment extensions loaded (classes, instances and notation, so
statement text can be elaborated) and, for each request line `{"hash", "decl", "text"}`, prints
`{"hash", "ok", "why"}`: `ok` when the text elaborates here, on its own with nothing opened, to a
term definitionally equal to the declaration's type with every universe parameter set to 0.
That is the importer's `roundTrips`. Everything it prints is read again by `tools/faithful.py`.
-/

namespace ArginfFaithful

def check (decl : Name) (text : String) : MetaM (Except String Unit) := do
  let some ci := (← getEnv).find? decl | return .error s!"{decl} is not in the upstream modules"
  let ty := ci.instantiateTypeLevelParams (ci.levelParams.map fun _ => Level.zero)
  ArginfImport.roundTrips text ty

/-- A declaration name as `faithful.py` passes it: dotted, components may be «quoted». -/
def declName (s : String) : Name :=
  (Syntax.decodeNameLit ("`" ++ s)).getD s.toName

def row (h : String) (r : Except String Unit) : String :=
  let (ok, why) := match r with | .ok () => (true, "") | .error e => (false, e)
  (Json.mkObj [("hash", Json.str h), ("ok", Json.bool ok), ("why", Json.str why)]).compress

end ArginfFaithful

unsafe def main (args : List String) : IO UInt32 := do
  let [modsFile, reqFile] := args
    | IO.eprintln "usage: Run.lean <modules file> <request file>"; return 2
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines modsFile).filter (· ≠ "")
  let imports := mods.map fun m => ({ module := ArginfFaithful.declName m } : Import)
  enableInitializersExecution
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
  for line in ← IO.FS.lines reqFile do
    if line.isEmpty then continue
    let .ok j := Json.parse line | IO.eprintln "bad request line"; return 1
    let (.ok h, .ok d, .ok t) := (j.getObjValAs? String "hash", j.getObjValAs? String "decl",
        j.getObjValAs? String "text") | IO.eprintln "bad request fields"; return 1
    let r ← try
        let ctx : Core.Context := { fileName := "<faithful>", fileMap := default }
        let (r, _) ← ((ArginfImport.withOpts {} (ArginfFaithful.check (ArginfFaithful.declName d) t)).run' {} {}).toIO
          ctx { env }
        pure r
      catch e => pure (.error s!"error: {e}")
    IO.println (ArginfFaithful.row h r)
  return 0
