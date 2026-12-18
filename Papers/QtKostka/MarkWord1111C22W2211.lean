module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.SmallSort4
public import Papers.QtKostka.TableFor22
import Mathlib.Tactic.FinCases

/-!
# Word 2211 on diagram (1,1,1,1)

Content (2,2). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 2211. -/
def terms1111_22_2211 : List (OrbitTerm 4) :=
  [(![0,0,0,0],50),
   (![0,1,0,0],34),
   (![1,0,0,0],34),
   (![0,2,0,0],38),
   (![2,0,0,0],38),
   (![1,1,0,0],39),
   (![1,2,0,0],52),
   (![2,1,0,0],52),
   (![2,2,0,0],20)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges1111_22_2211 : List (ExchangeRow 4) :=
  [(![2,3,0,1],![2,3,0,1],[0,1,0,29]),
   (![3,2,0,1],![2,3,1,0],[0,0,0,0]),
   (![2,3,1,0],![3,2,0,1],[0,0,0,0]),
   (![3,2,1,0],![3,2,1,0],[0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms1111_22_2211_valid : Packet (![2,2] : Fin 2 → ℕ) 4 terms1111_22_2211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms1111_22_2211_higher :
    ∀ t ∈ entries22, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 4)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3] t.1)) ∧ i ∉ ({1} : Finset (Fin 4)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3] t.1) →
      ZeroRefinement (![2,2] : Fin 2 → ℕ) ![1,2,3,4] terms1111_22_2211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges1111_22_2211_valid :
    ChecksRows ![1,2,3,4] terms1111_22_2211 [1] exchanges1111_22_2211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 2211 on (1,1,1,1). -/
theorem marked1111_22_2211 : MarkedEntry tinyShape1111 tinyContent22 ![1,1,0,0] := by
  refine marked_of_table (A := exchanges1111_22_2211) tinyEdges1111 tinyLabels1111
    tinyContent22 tinyConj22 entries22_full entries22_positions
    entries22_full tinySort22 ![1,1,0,0] ![1,0,3,2]
    ?_ ?_ ?_ ?_ terms1111_22_2211_valid ?_ ?_ ?_ ?_ exchanges1111_22_2211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3] ![1,2,3,4] (![1,1,0,0] : Fin 4 → Fin 2)).1 =
        {1} := by decide
    rw [hd]
    exact terms1111_22_2211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
