# Architecture

The proof tree has two inputs. Its output is a module called `Solution`.

```text
Mathlib
  +-- SymmetricFunctions (343 modules)
  |     +-- Papers.QtKostka (591 modules, ending at Main)
  |           +------------------------------+
  +-- QtKostka.ChallengeDefs (specification)  |
  |           +------------------------------+
  |                    |
  |       AlgebraBridge and WordBridge
  |                    |
  |                 Bridge
  |                    |
  |                 Solution
  |
  +-- Challenge (separate comparator input)
```

The [dependency manifest](../lake-manifest.json) fixes every package revision. Core modules
supply algebra independent of any paper. The shared model entries package signed alphabets and
marked polynomials. The paper uses only the named Core and Models entries from that layer.
The complete import closure of [Main](../Papers/QtKostka/Main.lean) is listed with file
digests in [library.sha256](../audit/library.sha256).

## Where to start in the library

| Topic | Files |
|---|---|
| Stable specialization and Schur coordinates | [Stable](../SymmetricFunctions/Stable.lean), [SchurSemantics](../SymmetricFunctions/SchurSemantics.lean), [ModifiedKostka](../SymmetricFunctions/ModifiedKostka.lean) |
| Shape, reading positions and content | [Diagram](../Papers/QtKostka/Diagram.lean), [Attack](../Papers/QtKostka/Attack.lean), [Content](../Papers/QtKostka/Content.lean) |
| Incidence algorithm | [LeftmostSort](../Papers/QtKostka/LeftmostSort.lean), [IncidenceSteps](../Papers/QtKostka/IncidenceSteps.lean), [IncidenceTable](../Papers/QtKostka/IncidenceTable.lean) |
| Linear algebra of ordered fibers | [FiberDuality](../Papers/QtKostka/FiberDuality.lean), [WordInterpolation](../Papers/QtKostka/WordInterpolation.lean) |
| Finite Hecke algebras and multiplicities | [TypeAHecke](../SymmetricFunctions/TypeAHecke.lean), [SpechtFiltration](../Papers/QtKostka/SpechtFiltration.lean), [RankDifference](../Papers/QtKostka/RankDifference.lean) |
| The two support arguments | [QFlag](../Papers/QtKostka/QFlag.lean), [TFlag](../Papers/QtKostka/TFlag.lean), [HHL](../Papers/QtKostka/HHL.lean) |
| The list algorithm | [DescentInventory](../Papers/QtKostka/DescentInventory.lean), [TableauIndex](../Papers/QtKostka/TableauIndex.lean), [TableauAssignment](../Papers/QtKostka/TableauAssignment.lean) |
| Supplementary width restriction and small orders | [NarrowFormula](../Papers/QtKostka/NarrowFormula.lean), [SmallYamanouchi](../Papers/QtKostka/SmallYamanouchi.lean) |

## Audit boundary

The comparator challenge imports only Mathlib modules. The proof side has a verbatim copy of
the specification, including the elementary proofs needed for finite indices. Both sides
name these declarations in `QtKostka.Challenge`. The hole-free implementation connects them
to the library in namespace `QtKostka.Bridge`. Lake compares the values of the definitions
reachable from the 13 statements. [The configuration](../comparator.json) has an empty
definition target list so every such definition is compared in full.

The default build contains 939 source files in the closure of `Solution`. The stand-alone
examples, the verification utilities and the deliberately incomplete comparator input are
outside the proof import graph. [The hygiene checker](../Verification/hygiene.py) enforces
these boundaries. [The declaration graph](../Verification/Graph.lean) records direct
references from types and values, including imported mathematical constants and compiler
helpers. The named export carries the entire transitive proof and type dependencies.
