module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor2111
public import Papers.QtKostka.TableFor41
import Mathlib.Tactic.FinCases

/-!
# Word 41321 on diagram (2,2,1)

Content (2,1,1,1). Check the higher zero values and all 2 refinements
for the nonzero output. The polynomial has degree at most 3.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 41321. -/
def terms221_2111_41321 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],48468),
   (![0,0,0,1,0],110953),
   (![0,0,1,0,0],110953),
   (![0,1,0,0,0],110953),
   (![1,0,0,0,0],110953),
   (![0,0,1,1,0],70100),
   (![0,1,0,1,0],70100),
   (![0,1,1,0,0],70100),
   (![1,0,0,1,0],70100),
   (![1,0,1,0,0],70100),
   (![1,1,0,0,0],70100),
   (![0,1,1,1,0],162117),
   (![1,0,1,1,0],162117),
   (![1,1,0,1,0],162117),
   (![1,1,1,0,0],162117)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges221_2111_41321 : List (ExchangeRow 5) :=
  [(![4,0,3,2,1],![1,4,3,2,0],[0,56064,56065,0,0,46721,0,0,0,0,0,191681,0,0,0,0]),
   (![4,1,3,2,0],![4,1,3,2,0],[0,56065,56065,0,0,46721,0,0,0,0,0,191681,0,0,0,32832])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms221_2111_41321_valid : Packet (![4,1] : Fin 2 → ℕ) 3 terms221_2111_41321 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms221_2111_41321_higher :
    ∀ t ∈ entries41, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1) →
      ZeroRefinement (![4,1] : Fin 2 → ℕ) ![4,5,1,6,2] terms221_2111_41321 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges221_2111_41321_valid :
    ChecksRows ![4,5,1,6,2] terms221_2111_41321 [1,2,3] exchanges221_2111_41321 := by
  unfold ChecksRows
  decide

/-- The original test selects word 41321 on (2,2,1). -/
theorem marked221_2111_41321 : MarkedEntry tinyShape221 tinyContent2111 ![3,0,2,1,0] := by
  refine marked_of_table (A := exchanges221_2111_41321) tinyEdges221 tinyLabels221
    tinyContent2111 tinyConj2111 entries2111_full entries2111_positions
    entries41_full tinySort2111 ![3,0,2,1,0] ![0,2,3,4,1]
    ?_ ?_ ?_ ?_ terms221_2111_41321_valid ?_ ?_ ?_ ?_ exchanges221_2111_41321_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] (![3,0,2,1,0] : Fin 5 → Fin 4)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms221_2111_41321_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
