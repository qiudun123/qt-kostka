module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 23121 on diagram (2,2,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 6.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 23121. -/
def terms221_221_23121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],217325),
   (![0,0,1,0,0],28396),
   (![0,1,0,0,0],28396),
   (![1,0,0,0,0],28396),
   (![0,0,2,0,0],225045),
   (![0,2,0,0,0],225045),
   (![2,0,0,0,0],225045),
   (![0,1,1,0,0],104460),
   (![1,0,1,0,0],104460),
   (![1,1,0,0,0],104460),
   (![0,1,2,0,0],221549),
   (![0,2,1,0,0],221549),
   (![1,0,2,0,0],221549),
   (![1,2,0,0,0],221549),
   (![2,0,1,0,0],221549),
   (![2,1,0,0,0],221549),
   (![0,2,2,0,0],44682),
   (![2,0,2,0,0],44682),
   (![2,2,0,0,0],44682),
   (![1,1,1,0,0],125443),
   (![1,1,2,0,0],25344),
   (![1,2,1,0,0],25344),
   (![2,1,1,0,0],25344),
   (![1,2,2,0,0],225142),
   (![2,1,2,0,0],225142),
   (![2,2,1,0,0],225142),
   (![2,2,2,0,0],20853)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges221_221_23121 : List (ExchangeRow 5) :=
  [(![2,4,0,3,1],![2,4,0,3,1],[0,261633,0,224256,0,0,112128,0,0,0,0,0,0,141047,0,0]),
   (![3,4,0,2,1],![2,4,3,0,1],[0,261632,0,152509,0,0,152509,0,0,0,0,0,0,141047,0,0]),
   (![2,4,1,3,0],![4,2,0,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,1,2,0],![4,2,3,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms221_221_23121_valid : Packet (![3,2] : Fin 2 → ℕ) 6 terms221_221_23121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms221_221_23121_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1)) ∧ i ∉ ({1} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![4,5,1,6,2] terms221_221_23121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges221_221_23121_valid :
    ChecksRows ![4,5,1,6,2] terms221_221_23121 [1,3,2] exchanges221_221_23121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 23121 on (2,2,1). -/
theorem marked221_221_23121 : MarkedEntry tinyShape221 tinyContent221 ![1,2,0,1,0] := by
  refine marked_of_table (A := exchanges221_221_23121) tinyEdges221 tinyLabels221
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![1,2,0,1,0] ![1,3,0,4,2]
    ?_ ?_ ?_ ?_ terms221_221_23121_valid ?_ ?_ ?_ ?_ exchanges221_221_23121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] (![1,2,0,1,0] : Fin 5 → Fin 3)).1 =
        {1} := by decide
    rw [hd]
    exact terms221_221_23121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
