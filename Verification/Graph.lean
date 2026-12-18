import Solution
import Lean
import Lake.Check.Util

open Lean

private def isProjectModule (m : Name) : Bool :=
  (`SymmetricFunctions).isPrefixOf m || (`Papers.QtKostka).isPrefixOf m ||
    (`QtKostka).isPrefixOf m || m == `Solution

private def stringNames (xs : Array Name) : Json :=
  toJson ((xs.qsort Name.lt).map fun x => x.toString)

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let mut count := 0
  for (name, ci) in env.checked.get.constants.map₁.toList do
    let some i := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[i.toNat]!
    if !isProjectModule m then continue
    let ty := ci.type.getUsedConstants
    let refs := (Lake.Check.runForUsedConsts (m := StateM NameSet) ci fun n =>
      modify (·.insert n)).run {} |>.2
    let ax ← collectAxioms name
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "def"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "recursor"
    let row := Json.mkObj [("module", toJson m.toString), ("name", toJson name.toString),
      ("kind", toJson kind), ("axioms", stringNames ax), ("type", stringNames ty),
      ("references", stringNames (refs.erase name).toArray)]
    IO.println row.compress
    count := count + 1
  IO.println (Json.mkObj [("entries",toJson count)]).compress
