module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor2111
public import Papers.QtKostka.TableFor41
import Mathlib.Tactic.FinCases

/-!
# Word 43121 on diagram (1,1,1,1,1)

Content (2,1,1,1). Check the higher zero values and all 2 refinements
for the nonzero output. The polynomial has degree at most 2.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 43121. -/
def terms11111_2111_43121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],98112),
   (![0,0,0,1,0],83653),
   (![0,0,1,0,0],83653),
   (![0,1,0,0,0],83653),
   (![1,0,0,0,0],83653),
   (![0,0,1,1,0],174694),
   (![0,1,0,1,0],174694),
   (![0,1,1,0,0],174694),
   (![1,0,0,1,0],174694),
   (![1,0,1,0,0],174694),
   (![1,1,0,0,0],174694)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_2111_43121 : List (ExchangeRow 5) :=
  [(![4,3,0,2,1],![2,4,3,1,0],[0,261633,261632,0,0,131328,0,0,0,49056,0,196224,0,49056,0,0]),
   (![4,3,1,2,0],![4,2,3,1,0],[0,261632,261632,0,0,131328,0,65664,0,49056,0,196224,0,49056,0,98496])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_2111_43121_valid : Packet (![4,1] : Fin 2 → ℕ) 2 terms11111_2111_43121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_2111_43121_higher :
    ∀ t ∈ entries41, (∃ i, (∀ j, j < i → (j ∈ ({0,1,3} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({0,1,3} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![4,1] : Fin 2 → ℕ) ![1,2,3,4,5] terms11111_2111_43121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_2111_43121_valid :
    ChecksRows ![1,2,3,4,5] terms11111_2111_43121 [1,2,3] exchanges11111_2111_43121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 43121 on (1,1,1,1,1). -/
theorem marked11111_2111_43121 : MarkedEntry tinyShape11111 tinyContent2111 ![3,2,0,1,0] := by
  refine marked_of_table (A := exchanges11111_2111_43121) tinyEdges11111 tinyLabels11111
    tinyContent2111 tinyConj2111 entries2111_full entries2111_positions
    entries41_full tinySort2111 ![3,2,0,1,0] ![0,1,3,4,2]
    ?_ ?_ ?_ ?_ terms11111_2111_43121_valid ?_ ?_ ?_ ?_ exchanges11111_2111_43121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![3,2,0,1,0] : Fin 5 → Fin 4)).1 =
        {0,1,3} := by decide
    rw [hd]
    exact terms11111_2111_43121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
