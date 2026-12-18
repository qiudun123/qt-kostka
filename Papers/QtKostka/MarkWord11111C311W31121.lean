module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 31121 on diagram (1,1,1,1,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 5.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 31121. -/
def terms11111_311_31121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],66094),
   (![0,0,0,1,0],28563),
   (![0,0,1,0,0],176082),
   (![0,1,0,0,0],176082),
   (![1,0,0,0,0],176082),
   (![0,0,1,1,0],87457),
   (![0,1,0,1,0],87457),
   (![1,0,0,1,0],87457),
   (![0,0,2,0,0],104766),
   (![0,2,0,0,0],104766),
   (![2,0,0,0,0],104766),
   (![0,0,2,1,0],235603),
   (![0,2,0,1,0],235603),
   (![2,0,0,1,0],235603),
   (![0,1,1,0,0],122329),
   (![1,0,1,0,0],122329),
   (![1,1,0,0,0],122329),
   (![0,1,1,1,0],140090),
   (![1,0,1,1,0],140090),
   (![1,1,0,1,0],140090),
   (![0,1,2,0,0],246316),
   (![0,2,1,0,0],246316),
   (![1,0,2,0,0],246316),
   (![1,2,0,0,0],246316),
   (![2,0,1,0,0],246316),
   (![2,1,0,0,0],246316),
   (![0,1,2,1,0],212386),
   (![0,2,1,1,0],212386),
   (![1,0,2,1,0],212386),
   (![1,2,0,1,0],212386),
   (![2,0,1,1,0],212386),
   (![2,1,0,1,0],212386),
   (![0,2,2,0,0],141628),
   (![2,0,2,0,0],141628),
   (![2,2,0,0,0],141628),
   (![0,2,2,1,0],205587),
   (![2,0,2,1,0],205587),
   (![2,2,0,1,0],205587),
   (![1,1,1,0,0],130844)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_311_31121 : List (ExchangeRow 5) :=
  [(![4,0,1,3,2],![1,2,4,3,0],[0,261633,261632,0,0,112128,0,0,0,0,0,130816,0,0,0,0,0,0,0,0,0,0,0,65664,0,0,0,0,0,0,0,0]),
   (![4,0,2,3,1],![1,4,2,3,0],[0,149504,149504,0,112128,0,0,0,0,130816,0,0,0,0,0,0,0,0,0,65664,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,1,0,3,2],![2,1,4,3,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36936,0,0,0,0,0,0,0,9928]),
   (![4,1,2,3,0],![4,1,2,3,0],[0,112128,112128,0,112128,0,0,0,0,130816,0,0,0,0,0,0,0,0,0,65664,0,0,0,36936,0,0,0,0,0,0,0,20520]),
   (![4,2,0,3,1],![2,4,1,3,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,49248,0,49056,0,0,0,36936,0,0,0,0,0,0,24624,24624,0,0,24624,5840]),
   (![4,2,1,3,0],![4,2,1,3,0],[0,0,0,0,0,112128,0,0,0,0,0,130816,0,49248,0,32832,0,0,0,36936,0,0,0,65664,0,0,24624,24624,0,0,24624,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_311_31121_valid : Packet (![3,1,1] : Fin 3 → ℕ) 5 terms11111_311_31121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_311_31121_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({0,3} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({0,3} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![1,2,3,4,5] terms11111_311_31121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_311_31121_valid :
    ChecksRows ![1,2,3,4,5] terms11111_311_31121 [2,1,3,2] exchanges11111_311_31121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 31121 on (1,1,1,1,1). -/
theorem marked11111_311_31121 : MarkedEntry tinyShape11111 tinyContent311 ![2,0,0,1,0] := by
  refine marked_of_table (A := exchanges11111_311_31121) tinyEdges11111 tinyLabels11111
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![2,0,0,1,0] ![0,3,4,2,1]
    ?_ ?_ ?_ ?_ terms11111_311_31121_valid ?_ ?_ ?_ ?_ exchanges11111_311_31121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![2,0,0,1,0] : Fin 5 → Fin 3)).1 =
        {0,3} := by decide
    rw [hd]
    exact terms11111_311_31121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
