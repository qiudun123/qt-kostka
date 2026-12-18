module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 31211 on diagram (1,1,1,1,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 31211. -/
def terms11111_311_31211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],37376),
   (![0,0,0,1,0],2336),
   (![0,0,1,0,0],4672),
   (![0,1,0,0,0],4672),
   (![1,0,0,0,0],4672),
   (![0,0,1,1,0],292),
   (![0,1,0,1,0],292),
   (![1,0,0,1,0],292),
   (![0,0,2,0,0],209532),
   (![0,2,0,0,0],209532),
   (![2,0,0,0,0],209532),
   (![0,0,2,1,0],209575),
   (![0,2,0,1,0],209575),
   (![2,0,0,1,0],209575),
   (![0,1,1,0,0],53235),
   (![1,0,1,0,0],53235),
   (![1,1,0,0,0],53235),
   (![0,1,1,1,0],52383),
   (![1,0,1,1,0],52383),
   (![1,1,0,1,0],52383),
   (![0,1,2,0,0],17525),
   (![0,2,1,0,0],17525),
   (![1,0,2,0,0],17525),
   (![1,2,0,0,0],17525),
   (![2,0,1,0,0],17525),
   (![2,1,0,0,0],17525),
   (![0,1,2,1,0],83175),
   (![0,2,1,1,0],83175),
   (![1,0,2,1,0],83175),
   (![1,2,0,1,0],83175),
   (![2,0,1,1,0],83175),
   (![2,1,0,1,0],83175)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_311_31211 : List (ExchangeRow 5) :=
  [(![4,0,3,1,2],![1,3,4,2,0],[0,261633,261632,261632,261632,0,130816,0,0,131328,0,0,0,121728,0,0,0,0,0,158848,0,0,0,0,0,0,0,79424,0,0,0,0]),
   (![4,0,3,2,1],![1,4,3,2,0],[0,0,0,224256,0,261632,93440,0,0,0,0,131328,0,65664,0,0,0,0,0,0,0,0,0,158848,0,0,0,98496,0,0,0,0]),
   (![4,1,3,0,2],![3,1,4,2,0],[0,37376,37376,130816,261632,0,130816,0,0,131328,0,0,0,121728,0,0,0,0,0,158848,0,0,0,19856,0,0,0,79424,0,0,0,54960]),
   (![4,1,3,2,0],![4,1,3,2,0],[0,0,0,93440,0,0,93440,0,0,0,0,0,0,65664,0,0,0,0,0,0,0,0,0,19856,0,0,0,98496,0,0,0,57456]),
   (![4,2,3,0,1],![3,4,1,2,0],[0,224256,224256,0,0,261632,0,0,0,0,0,131328,0,23360,0,65664,0,0,0,19856,0,0,0,158848,0,0,0,30432,0,0,0,79424]),
   (![4,2,3,1,0],![4,3,1,2,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,23360,0,0,0,0,0,19856,0,0,0,0,0,0,0,30432,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_311_31211_valid : Packet (![3,1,1] : Fin 3 → ℕ) 4 terms11111_311_31211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_311_31211_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![1,2,3,4,5] terms11111_311_31211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_311_31211_valid :
    ChecksRows ![1,2,3,4,5] terms11111_311_31211 [2,1,3,2] exchanges11111_311_31211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 31211 on (1,1,1,1,1). -/
theorem marked11111_311_31211 : MarkedEntry tinyShape11111 tinyContent311 ![2,0,1,0,0] := by
  refine marked_of_table (A := exchanges11111_311_31211) tinyEdges11111 tinyLabels11111
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![2,0,1,0,0] ![0,2,4,3,1]
    ?_ ?_ ?_ ?_ terms11111_311_31211_valid ?_ ?_ ?_ ?_ exchanges11111_311_31211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![2,0,1,0,0] : Fin 5 → Fin 3)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms11111_311_31211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
