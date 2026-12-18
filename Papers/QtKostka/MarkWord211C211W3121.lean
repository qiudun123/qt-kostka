module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.SmallSort4
public import Papers.QtKostka.TableFor211
public import Papers.QtKostka.TableFor31
import Mathlib.Tactic.FinCases

/-!
# Word 3121 on diagram (2,1,1)

Content (2,1,1). Check the higher zero values and all 2 refinements
for the nonzero output. The polynomial has degree at most 2.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 3121. -/
def terms211_211_3121 : List (OrbitTerm 4) :=
  [(![0,0,0,0],46),
   (![0,0,1,0],2),
   (![0,1,0,0],2),
   (![1,0,0,0],2),
   (![0,1,1,0],7),
   (![1,0,1,0],7),
   (![1,1,0,0],7)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges211_211_3121 : List (ExchangeRow 4) :=
  [(![3,0,2,1],![1,3,2,0],[0,12,13,0,0,47,0,0]),
   (![3,1,2,0],![3,1,2,0],[0,13,13,0,0,47,0,18])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms211_211_3121_valid : Packet (![3,1] : Fin 2 → ℕ) 2 terms211_211_3121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms211_211_3121_higher :
    ∀ t ∈ entries31, (∃ i, (∀ j, j < i → (j ∈ ({0} : Finset (Fin 4)) ↔
        j ∈ tableWeak {0,1} ![1,2,2,3] t.1)) ∧ i ∉ ({0} : Finset (Fin 4)) ∧
          i ∈ tableWeak {0,1} ![1,2,2,3] t.1) →
      ZeroRefinement (![3,1] : Fin 2 → ℕ) ![3,4,5,1] terms211_211_3121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges211_211_3121_valid :
    ChecksRows ![3,4,5,1] terms211_211_3121 [1,2] exchanges211_211_3121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 3121 on (2,1,1). -/
theorem marked211_211_3121 : MarkedEntry tinyShape211 tinyContent211 ![2,0,1,0] := by
  refine marked_of_table (A := exchanges211_211_3121) tinyEdges211 tinyLabels211
    tinyContent211 tinyConj211 entries211_full entries211_positions
    entries31_full tinySort211 ![2,0,1,0] ![0,2,3,1]
    ?_ ?_ ?_ ?_ terms211_211_3121_valid ?_ ?_ ?_ ?_ exchanges211_211_3121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1} ![1,2,2,3] ![1,2,4,4] (![2,0,1,0] : Fin 4 → Fin 3)).1 =
        {0} := by decide
    rw [hd]
    exact terms211_211_3121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
