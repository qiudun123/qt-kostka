module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 23211 on diagram (2,2,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 5.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 23211. -/
def terms221_221_23211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],170168),
   (![0,0,1,0,0],202053),
   (![0,1,0,0,0],202053),
   (![1,0,0,0,0],202053),
   (![0,1,1,0,0],217197),
   (![1,0,1,0,0],217197),
   (![1,1,0,0,0],217197),
   (![0,1,2,0,0],196148),
   (![0,2,1,0,0],196148),
   (![1,0,2,0,0],196148),
   (![1,2,0,0,0],196148),
   (![2,0,1,0,0],196148),
   (![2,1,0,0,0],196148),
   (![0,2,2,0,0],169649),
   (![2,0,2,0,0],169649),
   (![2,2,0,0,0],169649),
   (![1,1,1,0,0],113235),
   (![1,2,2,0,0],144805),
   (![2,1,2,0,0],144805),
   (![2,2,1,0,0],144805)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges221_221_23211 : List (ExchangeRow 5) :=
  [(![2,4,3,0,1],![3,4,0,2,1],[0,112128,56065,93440,186881,131328,1,56064,131328,0,131328,0,131328,127798,131328,0]),
   (![3,4,2,0,1],![3,4,2,0,1],[0,112130,56065,46721,56065,0,46721,0,0,131328,0,0,0,127798,0,0]),
   (![2,4,3,1,0],![4,3,0,2,1],[0,93440,56065,28034,186881,131328,158849,1,131328,0,131328,0,131328,23360,131328,0]),
   (![3,4,2,1,0],![4,3,2,0,1],[0,93443,56065,28032,56065,0,28032,0,0,131328,0,0,0,23360,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms221_221_23211_valid : Packet (![3,2] : Fin 2 → ℕ) 5 terms221_221_23211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms221_221_23211_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({1,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1)) ∧ i ∉ ({1,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![4,5,1,6,2] terms221_221_23211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges221_221_23211_valid :
    ChecksRows ![4,5,1,6,2] terms221_221_23211 [1,3,2] exchanges221_221_23211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 23211 on (2,2,1). -/
theorem marked221_221_23211 : MarkedEntry tinyShape221 tinyContent221 ![1,2,1,0,0] := by
  refine marked_of_table (A := exchanges221_221_23211) tinyEdges221 tinyLabels221
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![1,2,1,0,0] ![1,2,0,4,3]
    ?_ ?_ ?_ ?_ terms221_221_23211_valid ?_ ?_ ?_ ?_ exchanges221_221_23211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] (![1,2,1,0,0] : Fin 5 → Fin 3)).1 =
        {1,2} := by decide
    rw [hd]
    exact terms221_221_23211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
