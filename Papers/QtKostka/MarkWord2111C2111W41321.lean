module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor2111
public import Papers.QtKostka.TableFor41
import Mathlib.Tactic.FinCases

/-!
# Word 41321 on diagram (2,1,1,1)

Content (2,1,1,1). Check the higher zero values and all 2 refinements
for the nonzero output. The polynomial has degree at most 3.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 41321. -/
def terms2111_2111_41321 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],74752),
   (![0,0,0,1,0],159705),
   (![0,0,1,0,0],159705),
   (![0,1,0,0,0],159705),
   (![1,0,0,0,0],159705),
   (![0,0,1,1,0],87457),
   (![0,1,0,1,0],87457),
   (![0,1,1,0,0],87457),
   (![1,0,0,1,0],87457),
   (![1,0,1,0,0],87457),
   (![1,1,0,0,0],87457),
   (![0,1,1,1,0],249129),
   (![1,0,1,1,0],249129),
   (![1,1,0,1,0],249129),
   (![1,1,1,0,0],249129)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_2111_41321 : List (ExchangeRow 5) :=
  [(![4,0,3,2,1],![1,4,3,2,0],[0,56064,224257,18688,243456,0,243456,0,0,158848,0,0,0,158848,0,0]),
   (![4,1,3,2,0],![4,1,3,2,0],[0,56065,224257,243456,243456,0,243456,0,0,158848,0,0,0,158848,0,32832])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_2111_41321_valid : Packet (![4,1] : Fin 2 → ℕ) 3 terms2111_2111_41321 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_2111_41321_higher :
    ∀ t ∈ entries41, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![4,1] : Fin 2 → ℕ) ![3,4,5,6,1] terms2111_2111_41321 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_2111_41321_valid :
    ChecksRows ![3,4,5,6,1] terms2111_2111_41321 [1,2,3] exchanges2111_2111_41321 := by
  unfold ChecksRows
  decide

/-- The original test selects word 41321 on (2,1,1,1). -/
theorem marked2111_2111_41321 : MarkedEntry tinyShape2111 tinyContent2111 ![3,0,2,1,0] := by
  refine marked_of_table (A := exchanges2111_2111_41321) tinyEdges2111 tinyLabels2111
    tinyContent2111 tinyConj2111 entries2111_full entries2111_positions
    entries41_full tinySort2111 ![3,0,2,1,0] ![0,2,3,4,1]
    ?_ ?_ ?_ ?_ terms2111_2111_41321_valid ?_ ?_ ?_ ?_ exchanges2111_2111_41321_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![3,0,2,1,0] : Fin 5 → Fin 4)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms2111_2111_41321_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
