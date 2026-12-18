module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.SmallSort4
public import Papers.QtKostka.TableFor211
public import Papers.QtKostka.TableFor31
import Mathlib.Tactic.FinCases

/-!
# Word 3121 on diagram (1,1,1,1)

Content (2,1,1). Check the higher zero values and all 2 refinements
for the nonzero output. The polynomial has degree at most 2.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 3121. -/
def terms1111_211_3121 : List (OrbitTerm 4) :=
  [(![0,0,0,0],62),
   (![0,0,1,0],58),
   (![0,1,0,0],58),
   (![1,0,0,0],58),
   (![0,1,1,0],33),
   (![1,0,1,0],33),
   (![1,1,0,0],33)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges1111_211_3121 : List (ExchangeRow 4) :=
  [(![3,0,2,1],![1,3,2,0],[0,57,56,0,0,36,0,0]),
   (![3,1,2,0],![3,1,2,0],[0,56,56,0,0,36,0,18])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms1111_211_3121_valid : Packet (![3,1] : Fin 2 → ℕ) 2 terms1111_211_3121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms1111_211_3121_higher :
    ∀ t ∈ entries31, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 4)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 4)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3] t.1) →
      ZeroRefinement (![3,1] : Fin 2 → ℕ) ![1,2,3,4] terms1111_211_3121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges1111_211_3121_valid :
    ChecksRows ![1,2,3,4] terms1111_211_3121 [1,2] exchanges1111_211_3121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 3121 on (1,1,1,1). -/
theorem marked1111_211_3121 : MarkedEntry tinyShape1111 tinyContent211 ![2,0,1,0] := by
  refine marked_of_table (A := exchanges1111_211_3121) tinyEdges1111 tinyLabels1111
    tinyContent211 tinyConj211 entries211_full entries211_positions
    entries31_full tinySort211 ![2,0,1,0] ![0,2,3,1]
    ?_ ?_ ?_ ?_ terms1111_211_3121_valid ?_ ?_ ?_ ?_ exchanges1111_211_3121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3] ![1,2,3,4] (![2,0,1,0] : Fin 4 → Fin 3)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms1111_211_3121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
