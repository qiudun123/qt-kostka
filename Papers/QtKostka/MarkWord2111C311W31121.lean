module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 31121 on diagram (2,1,1,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 5.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 31121. -/
def terms2111_311_31121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],185128),
   (![0,0,0,1,0],25631),
   (![0,0,1,0,0],201324),
   (![0,1,0,0,0],201324),
   (![1,0,0,0,0],201324),
   (![0,0,1,1,0],140200),
   (![0,1,0,1,0],140200),
   (![1,0,0,1,0],140200),
   (![0,0,2,0,0],15567),
   (![0,2,0,0,0],15567),
   (![2,0,0,0,0],15567),
   (![0,0,2,1,0],61579),
   (![0,2,0,1,0],61579),
   (![2,0,0,1,0],61579),
   (![0,1,1,0,0],256784),
   (![1,0,1,0,0],256784),
   (![1,1,0,0,0],256784),
   (![0,1,1,1,0],82404),
   (![1,0,1,1,0],82404),
   (![1,1,0,1,0],82404),
   (![0,1,2,0,0],163655),
   (![0,2,1,0,0],163655),
   (![1,0,2,0,0],163655),
   (![1,2,0,0,0],163655),
   (![2,0,1,0,0],163655),
   (![2,1,0,0,0],163655),
   (![0,1,2,1,0],31173),
   (![0,2,1,1,0],31173),
   (![1,0,2,1,0],31173),
   (![1,2,0,1,0],31173),
   (![2,0,1,1,0],31173),
   (![2,1,0,1,0],31173),
   (![0,2,2,0,0],241529),
   (![2,0,2,0,0],241529),
   (![2,2,0,0,0],241529),
   (![0,2,2,1,0],237429),
   (![2,0,2,1,0],237429),
   (![2,2,0,1,0],237429),
   (![1,1,1,0,0],80672)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_311_31121 : List (ExchangeRow 5) :=
  [(![4,0,1,3,2],![1,2,4,3,0],[0,183722,183723,0,0,46721,0,0,0,0,0,98113,0,0,0,0,0,0,0,0,0,0,0,246241,0,0,0,0,0,0,0,0]),
   (![4,0,2,3,1],![1,4,2,3,0],[0,162602,162602,0,46721,0,0,0,0,98113,0,0,0,0,0,0,0,0,0,246241,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,1,0,3,2],![2,1,4,3,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,177167,0,0,0,0,0,0,0,18688]),
   (![4,1,2,3,0],![4,1,2,3,0],[0,46721,46721,0,46721,0,0,0,0,98113,0,0,0,0,0,0,0,0,0,246241,0,0,0,177167,0,0,0,0,0,0,0,40880]),
   (![4,2,0,3,1],![2,4,1,3,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,142271,0,258762,0,0,0,177167,0,0,0,0,0,0,201951,201951,0,0,201951,46720]),
   (![4,2,1,3,0],![4,2,1,3,0],[0,0,0,0,0,46721,0,0,0,0,0,98113,0,142271,0,249130,0,0,0,177167,0,0,0,246241,0,0,201951,201951,0,0,201951,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_311_31121_valid : Packet (![3,1,1] : Fin 3 → ℕ) 5 terms2111_311_31121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_311_31121_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({0} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({0} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![3,4,5,6,1] terms2111_311_31121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_311_31121_valid :
    ChecksRows ![3,4,5,6,1] terms2111_311_31121 [2,1,3,2] exchanges2111_311_31121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 31121 on (2,1,1,1). -/
theorem marked2111_311_31121 : MarkedEntry tinyShape2111 tinyContent311 ![2,0,0,1,0] := by
  refine marked_of_table (A := exchanges2111_311_31121) tinyEdges2111 tinyLabels2111
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![2,0,0,1,0] ![0,3,4,2,1]
    ?_ ?_ ?_ ?_ terms2111_311_31121_valid ?_ ?_ ?_ ?_ exchanges2111_311_31121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![2,0,0,1,0] : Fin 5 → Fin 3)).1 =
        {0} := by decide
    rw [hd]
    exact terms2111_311_31121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
