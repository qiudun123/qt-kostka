module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 32211 on diagram (2,1,1,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 32211. -/
def terms2111_221_32211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],135465),
   (![0,0,1,0,0],62840),
   (![0,1,0,0,0],62840),
   (![1,0,0,0,0],62840),
   (![0,0,2,0,0],223618),
   (![0,2,0,0,0],223618),
   (![2,0,0,0,0],223618),
   (![0,1,1,0,0],132146),
   (![1,0,1,0,0],132146),
   (![1,1,0,0,0],132146),
   (![0,2,2,0,0],218806),
   (![2,0,2,0,0],218806),
   (![2,2,0,0,0],218806)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_221_32211 : List (ExchangeRow 5) :=
  [(![4,2,3,0,1],![3,4,1,2,0],[0,126857,0,11234,227938,194245,238393,227936,227938,0,227938,24281,227938,0,227938,84726]),
   (![4,3,2,0,1],![3,4,2,1,0],[0,0,0,0,0,27502,0,67782,0,227938,0,24281,0,0,0,253720]),
   (![4,2,3,1,0],![4,3,1,2,0],[0,126856,0,71756,227938,194245,194245,31713,227938,0,227938,24281,227938,0,227938,183095]),
   (![4,3,2,1,0],![4,3,2,1,0],[0,0,0,0,0,27502,0,220345,0,227938,0,24281,0,0,0,145805])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_221_32211_valid : Packet (![3,2] : Fin 2 → ℕ) 4 terms2111_221_32211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_221_32211_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![3,4,5,6,1] terms2111_221_32211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_221_32211_valid :
    ChecksRows ![3,4,5,6,1] terms2111_221_32211 [1,3,2] exchanges2111_221_32211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 32211 on (2,1,1,1). -/
theorem marked2111_221_32211 : MarkedEntry tinyShape2111 tinyContent221 ![2,1,1,0,0] := by
  refine marked_of_table (A := exchanges2111_221_32211) tinyEdges2111 tinyLabels2111
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![2,1,1,0,0] ![0,2,1,4,3]
    ?_ ?_ ?_ ?_ terms2111_221_32211_valid ?_ ?_ ?_ ?_ exchanges2111_221_32211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![2,1,1,0,0] : Fin 5 → Fin 3)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms2111_221_32211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
