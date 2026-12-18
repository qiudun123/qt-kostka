module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 23121 on diagram (2,1,1,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 6.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 23121. -/
def terms2111_221_23121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],67918),
   (![0,0,1,0,0],226561),
   (![0,1,0,0,0],226561),
   (![1,0,0,0,0],226561),
   (![0,0,2,0,0],85733),
   (![0,2,0,0,0],85733),
   (![2,0,0,0,0],85733),
   (![0,1,1,0,0],27308),
   (![1,0,1,0,0],27308),
   (![1,1,0,0,0],27308),
   (![0,1,2,0,0],196701),
   (![0,2,1,0,0],196701),
   (![1,0,2,0,0],196701),
   (![1,2,0,0,0],196701),
   (![2,0,1,0,0],196701),
   (![2,1,0,0,0],196701),
   (![0,2,2,0,0],58657),
   (![2,0,2,0,0],58657),
   (![2,2,0,0,0],58657),
   (![1,1,1,0,0],116704),
   (![1,1,2,0,0],175436),
   (![1,2,1,0,0],175436),
   (![2,1,1,0,0],175436),
   (![1,2,2,0,0],154862),
   (![2,1,2,0,0],154862),
   (![2,2,1,0,0],154862),
   (![2,2,2,0,0],204969)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_221_23121 : List (ExchangeRow 5) :=
  [(![2,4,0,3,1],![2,4,0,3,1],[0,68437,72959,56064,162602,223189,91861,162602,223189,0,223189,0,223189,0,223189,0]),
   (![3,4,0,2,1],![2,4,3,0,1],[0,247551,72959,0,72959,0,0,0,0,223189,0,0,0,0,0,0]),
   (![2,4,1,3,0],![4,2,0,3,1],[0,250196,72959,0,162602,223189,223189,183723,223189,0,223189,0,223189,0,223189,0]),
   (![3,4,1,2,0],![4,2,3,0,1],[0,72959,72959,0,72959,0,0,0,0,223189,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_221_23121_valid : Packet (![3,2] : Fin 2 → ℕ) 6 terms2111_221_23121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_221_23121_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({1} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![3,4,5,6,1] terms2111_221_23121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_221_23121_valid :
    ChecksRows ![3,4,5,6,1] terms2111_221_23121 [1,3,2] exchanges2111_221_23121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 23121 on (2,1,1,1). -/
theorem marked2111_221_23121 : MarkedEntry tinyShape2111 tinyContent221 ![1,2,0,1,0] := by
  refine marked_of_table (A := exchanges2111_221_23121) tinyEdges2111 tinyLabels2111
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![1,2,0,1,0] ![1,3,0,4,2]
    ?_ ?_ ?_ ?_ terms2111_221_23121_valid ?_ ?_ ?_ ?_ exchanges2111_221_23121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![1,2,0,1,0] : Fin 5 → Fin 3)).1 =
        {1} := by decide
    rw [hd]
    exact terms2111_221_23121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
