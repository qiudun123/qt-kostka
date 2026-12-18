import Lake.Check.Axioms
import Lake.Check.Compare

/-! Check the actual declarations in the named proof packet with the pinned official parser.
The mutations below affect only in-memory copies of the export. -/

open Lean LeanExport Lake.Check

private def reject (result : Except String Unit) (fragment : String) : IO Unit := do
  match result with
  | .ok _ => throw <| IO.userError "A negative control passed"
  | .error s =>
    unless s.contains fragment do throw <| IO.userError s
    IO.println s!"Rejected as required ({s})"

private def readPacket (path : String) : IO ExportedEnv := do
  parseStream <| .ofHandle (← IO.FS.Handle.mk path .read)

private def perturbed (e : ExportedEnv) (name : Name) (info : ConstantInfo) : ExportedEnv :=
  {e with constMap := e.constMap.insert name info}

private def namesFrom (f : String) : IO (Array Name) := do
  return (← IO.FS.lines f).map String.toName

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "Expected a packet directory"
  let challenge ← readPacket (dir ++ "/challenge.ndjson")
  let proof ← readPacket (dir ++ "/proof.ndjson")
  let targets ← namesFrom (dir ++ "/targets.txt")
  let thms ← namesFrom (dir ++ "/theorems.txt")
  let defs ← namesFrom (dir ++ "/definitions.txt")
  unless targets.size == 13 && targets.all thms.contains && thms.size > 0 && defs.size > 0 do
    throw <| IO.userError "Invalid target lists"
  let legal := #[`propext, `Classical.choice, `Quot.sound]
  IO.ofExcept <| checkAxioms proof thms defs legal
  for (ax, user) in usedAxioms proof do
    unless legal.contains ax do
      throw <| IO.userError s!"Forbidden axiom {ax} used by {user}"
  let compare := fun candidate => compareAt challenge candidate (targets ++ legal) #[] #[]
  IO.ofExcept <| compare proof
  IO.println s!"Guard verified {thms.size} theorem bodies and {defs.size} definitions"
  IO.println s!"Parsed {proof.constOrder.size} declarations in the transitive closure"
  let target := `QtKostka.Challenge.odd_formula
  let some (.thmInfo th) := proof.constMap[target]? | throw <| IO.userError "Missing target"
  let missing := {proof with constMap := proof.constMap.erase target}
  reject (checkAxioms missing thms defs legal) "Const not found in solution"
  let changed := perturbed proof target (.thmInfo {th with type := mkConst `True})
  reject (compare changed) "theorem statement do not match"
  let q := `QtKostka.Challenge.q
  let some (.defnInfo a) := proof.constMap[q]? | throw <| IO.userError "Missing q"
  let some (.defnInfo b) := proof.constMap[`QtKostka.Challenge.t]? | throw <| IO.userError "Missing t"
  reject (compare (perturbed proof q (.defnInfo {a with value := b.value})))
    "Const does not match"
  reject (checkAxioms challenge targets #[] legal) "Illegal axiom detected"
  IO.println "GUARD_PASS"
