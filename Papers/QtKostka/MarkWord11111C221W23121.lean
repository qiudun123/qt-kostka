module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 23121 on diagram (1,1,1,1,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 6.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 23121. -/
def terms11111_221_23121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],244608),
   (![0,0,1,0,0],54616),
   (![0,1,0,0,0],54616),
   (![1,0,0,0,0],54616),
   (![0,0,2,0,0],3822),
   (![0,2,0,0,0],3822),
   (![2,0,0,0,0],3822),
   (![0,1,1,0,0],145667),
   (![1,0,1,0,0],145667),
   (![1,1,0,0,0],145667),
   (![0,1,2,0,0],99221),
   (![0,2,1,0,0],99221),
   (![1,0,2,0,0],99221),
   (![1,2,0,0,0],99221),
   (![2,0,1,0,0],99221),
   (![2,1,0,0,0],99221),
   (![0,2,2,0,0],188747),
   (![2,0,2,0,0],188747),
   (![2,2,0,0,0],188747),
   (![1,1,1,0,0],224304),
   (![1,1,2,0,0],14588),
   (![1,2,1,0,0],14588),
   (![2,1,1,0,0],14588),
   (![1,2,2,0,0],87718),
   (![2,1,2,0,0],87718),
   (![2,2,1,0,0],87718),
   (![2,2,2,0,0],48093)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_221_23121 : List (ExchangeRow 5) :=
  [(![2,4,0,3,1],![2,4,0,3,1],[0,37377,112128,186881,18688,130816,261632,149504,130816,0,130816,0,130816,0,130816,0]),
   (![3,4,0,2,1],![2,4,3,0,1],[0,224256,112128,0,112128,0,0,0,0,130816,0,0,0,0,0,0]),
   (![2,4,1,3,0],![4,2,0,3,1],[0,149504,112128,0,18688,130816,130816,261632,130816,0,130816,0,130816,0,130816,0]),
   (![3,4,1,2,0],![4,2,3,0,1],[0,112128,112128,0,112128,0,0,0,0,130816,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_221_23121_valid : Packet (![3,2] : Fin 2 → ℕ) 6 terms11111_221_23121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_221_23121_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({1,3} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({1,3} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![1,2,3,4,5] terms11111_221_23121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_221_23121_valid :
    ChecksRows ![1,2,3,4,5] terms11111_221_23121 [1,3,2] exchanges11111_221_23121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 23121 on (1,1,1,1,1). -/
theorem marked11111_221_23121 : MarkedEntry tinyShape11111 tinyContent221 ![1,2,0,1,0] := by
  refine marked_of_table (A := exchanges11111_221_23121) tinyEdges11111 tinyLabels11111
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![1,2,0,1,0] ![1,3,0,4,2]
    ?_ ?_ ?_ ?_ terms11111_221_23121_valid ?_ ?_ ?_ ?_ exchanges11111_221_23121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![1,2,0,1,0] : Fin 5 → Fin 3)).1 =
        {1,3} := by decide
    rw [hd]
    exact terms11111_221_23121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
