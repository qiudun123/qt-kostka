module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 23211 on diagram (1,1,1,1,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 5.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 23211. -/
def terms11111_221_23211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],228038),
   (![0,0,1,0,0],142477),
   (![0,1,0,0,0],142477),
   (![1,0,0,0,0],142477),
   (![0,0,2,0,0],15567),
   (![0,2,0,0,0],15567),
   (![2,0,0,0,0],15567),
   (![0,1,1,0,0],45821),
   (![1,0,1,0,0],45821),
   (![1,1,0,0,0],45821),
   (![0,1,2,0,0],151383),
   (![0,2,1,0,0],151383),
   (![1,0,2,0,0],151383),
   (![1,2,0,0,0],151383),
   (![2,0,1,0,0],151383),
   (![2,1,0,0,0],151383),
   (![0,2,2,0,0],20601),
   (![2,0,2,0,0],20601),
   (![2,2,0,0,0],20601),
   (![1,1,1,0,0],139916),
   (![1,1,2,0,0],246316),
   (![1,2,1,0,0],246316),
   (![2,1,1,0,0],246316),
   (![1,2,2,0,0],70814),
   (![2,1,2,0,0],70814),
   (![2,2,1,0,0],70814)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_221_23211 : List (ExchangeRow 5) :=
  [(![2,4,3,0,1],![3,4,0,2,1],[0,261633,0,224257,0,0,243456,0,0,0,0,0,0,158848,0,0]),
   (![3,4,2,0,1],![3,4,2,0,1],[0,261632,0,131328,0,0,131328,0,0,0,0,0,0,158848,0,0]),
   (![2,4,3,1,0],![4,3,0,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,152703,0,0]),
   (![3,4,2,1,0],![4,3,2,0,1],[0,0,0,130816,0,0,130816,0,0,0,0,0,0,152703,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_221_23211_valid : Packet (![3,2] : Fin 2 → ℕ) 5 terms11111_221_23211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_221_23211_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({1,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({1,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![1,2,3,4,5] terms11111_221_23211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_221_23211_valid :
    ChecksRows ![1,2,3,4,5] terms11111_221_23211 [1,3,2] exchanges11111_221_23211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 23211 on (1,1,1,1,1). -/
theorem marked11111_221_23211 : MarkedEntry tinyShape11111 tinyContent221 ![1,2,1,0,0] := by
  refine marked_of_table (A := exchanges11111_221_23211) tinyEdges11111 tinyLabels11111
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![1,2,1,0,0] ![1,2,0,4,3]
    ?_ ?_ ?_ ?_ terms11111_221_23211_valid ?_ ?_ ?_ ?_ exchanges11111_221_23211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![1,2,1,0,0] : Fin 5 → Fin 3)).1 =
        {1,2} := by decide
    rw [hd]
    exact terms11111_221_23211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
