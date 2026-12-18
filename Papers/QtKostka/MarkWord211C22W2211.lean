module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.SmallSort4
public import Papers.QtKostka.TableFor22
import Mathlib.Tactic.FinCases

/-!
# Word 2211 on diagram (2,1,1)

Content (2,2). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 2211. -/
def terms211_22_2211 : List (OrbitTerm 4) :=
  [(![0,0,0,0],62),
   (![0,1,0,0],10),
   (![1,0,0,0],10),
   (![0,2,0,0],24),
   (![2,0,0,0],24),
   (![1,1,0,0],45),
   (![2,2,0,0],48)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges211_22_2211 : List (ExchangeRow 4) :=
  [(![2,3,0,1],![2,3,0,1],[0,52,0,7]),
   (![3,2,0,1],![2,3,1,0],[0,0,0,0]),
   (![2,3,1,0],![3,2,0,1],[0,53,0,11]),
   (![3,2,1,0],![3,2,1,0],[0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms211_22_2211_valid : Packet (![2,2] : Fin 2 → ℕ) 4 terms211_22_2211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms211_22_2211_higher :
    ∀ t ∈ entries22, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 4)) ↔
        j ∈ tableWeak {0,1} ![1,2,2,3] t.1)) ∧ i ∉ ({1} : Finset (Fin 4)) ∧
          i ∈ tableWeak {0,1} ![1,2,2,3] t.1) →
      ZeroRefinement (![2,2] : Fin 2 → ℕ) ![3,4,5,1] terms211_22_2211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges211_22_2211_valid :
    ChecksRows ![3,4,5,1] terms211_22_2211 [1] exchanges211_22_2211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 2211 on (2,1,1). -/
theorem marked211_22_2211 : MarkedEntry tinyShape211 tinyContent22 ![1,1,0,0] := by
  refine marked_of_table (A := exchanges211_22_2211) tinyEdges211 tinyLabels211
    tinyContent22 tinyConj22 entries22_full entries22_positions
    entries22_full tinySort22 ![1,1,0,0] ![1,0,3,2]
    ?_ ?_ ?_ ?_ terms211_22_2211_valid ?_ ?_ ?_ ?_ exchanges211_22_2211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1} ![1,2,2,3] ![1,2,4,4] (![1,1,0,0] : Fin 4 → Fin 2)).1 =
        {1} := by decide
    rw [hd]
    exact terms211_22_2211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
