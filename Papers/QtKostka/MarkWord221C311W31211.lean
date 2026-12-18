module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 31211 on diagram (2,2,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 31211. -/
def terms221_311_31211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],79442),
   (![0,0,0,1,0],179627),
   (![0,0,1,0,0],237543),
   (![0,1,0,0,0],237543),
   (![1,0,0,0,0],237543),
   (![0,0,1,1,0],249587),
   (![0,1,0,1,0],249587),
   (![1,0,0,1,0],249587),
   (![0,0,2,1,0],120125),
   (![0,2,0,1,0],120125),
   (![2,0,0,1,0],120125),
   (![0,1,1,0,0],240250),
   (![1,0,1,0,0],240250),
   (![1,1,0,0,0],240250),
   (![0,1,2,1,0],170792),
   (![0,2,1,1,0],170792),
   (![1,0,2,1,0],170792),
   (![1,2,0,1,0],170792),
   (![2,0,1,1,0],170792),
   (![2,1,0,1,0],170792)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges221_311_31211 : List (ExchangeRow 5) :=
  [(![4,0,3,1,2],![1,3,4,2,0],[0,244324,122162,122162,0,130817,0,118569,0,0,56064,109772,0,0,213217,176435,0,0,0,0,0,162602,0,96938,0,0,0,0,0,162602,0,125098]),
   (![4,0,3,2,1],![1,4,3,2,0],[0,90214,8755,228266,130817,0,114133,259799,56064,109772,0,0,172074,139370,80843,162602,0,162602,0,96938,0,0,0,0,162602,0,81301,190762,162602,0,81301,81301]),
   (![4,1,3,0,2],![3,1,4,2,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6164,0,0,0,0,0,0,0,68437]),
   (![4,1,3,2,0],![4,1,3,2,0],[0,186883,130817,27443,130817,0,114133,62549,56064,109772,0,0,172074,139370,162602,162602,0,162602,0,96938,0,0,0,6164,162602,0,81301,190762,162602,0,81301,29183]),
   (![4,2,3,0,1],![3,4,1,2,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,198924,0,113510,0,0,0,6164,0,0,0,0,0,0,176746,242539,0,0,176746,4672]),
   (![4,2,3,1,0],![4,3,1,2,0],[0,0,0,0,0,130817,0,0,0,0,56064,109772,0,198924,0,237739,0,0,0,6164,0,162602,0,96938,0,0,176746,242539,0,162602,176746,71467])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms221_311_31211_valid : Packet (![3,1,1] : Fin 3 → ℕ) 4 terms221_311_31211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms221_311_31211_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![4,5,1,6,2] terms221_311_31211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges221_311_31211_valid :
    ChecksRows ![4,5,1,6,2] terms221_311_31211 [2,1,3,2] exchanges221_311_31211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 31211 on (2,2,1). -/
theorem marked221_311_31211 : MarkedEntry tinyShape221 tinyContent311 ![2,0,1,0,0] := by
  refine marked_of_table (A := exchanges221_311_31211) tinyEdges221 tinyLabels221
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![2,0,1,0,0] ![0,2,4,3,1]
    ?_ ?_ ?_ ?_ terms221_311_31211_valid ?_ ?_ ?_ ?_ exchanges221_311_31211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] (![2,0,1,0,0] : Fin 5 → Fin 3)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms221_311_31211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
