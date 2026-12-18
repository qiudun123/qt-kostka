module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 13121 on diagram (2,1,1,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 6.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 13121. -/
def terms2111_311_13121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],74799),
   (![0,0,0,1,0],125393),
   (![0,0,1,0,0],177668),
   (![0,1,0,0,0],177668),
   (![1,0,0,0,0],177668),
   (![0,0,1,1,0],38384),
   (![0,1,0,1,0],38384),
   (![1,0,0,1,0],38384),
   (![0,0,2,0,0],104090),
   (![0,2,0,0,0],104090),
   (![2,0,0,0,0],104090),
   (![0,0,2,1,0],216340),
   (![0,2,0,1,0],216340),
   (![2,0,0,1,0],216340),
   (![0,1,1,0,0],198078),
   (![1,0,1,0,0],198078),
   (![1,1,0,0,0],198078),
   (![0,1,1,1,0],252365),
   (![1,0,1,1,0],252365),
   (![1,1,0,1,0],252365),
   (![0,1,2,0,0],238373),
   (![0,2,1,0,0],238373),
   (![1,0,2,0,0],238373),
   (![1,2,0,0,0],238373),
   (![2,0,1,0,0],238373),
   (![2,1,0,0,0],238373),
   (![0,1,2,1,0],48457),
   (![0,2,1,1,0],48457),
   (![1,0,2,1,0],48457),
   (![1,2,0,1,0],48457),
   (![2,0,1,1,0],48457),
   (![2,1,0,1,0],48457),
   (![0,2,2,0,0],201264),
   (![2,0,2,0,0],201264),
   (![2,2,0,0,0],201264),
   (![0,2,2,1,0],137617),
   (![2,0,2,1,0],137617),
   (![2,2,0,1,0],137617),
   (![1,1,1,0,0],76210),
   (![1,1,1,1,0],149613),
   (![1,1,2,0,0],157858),
   (![1,2,1,0,0],157858),
   (![2,1,1,0,0],157858),
   (![1,1,2,1,0],21349),
   (![1,2,1,1,0],21349),
   (![2,1,1,1,0],21349),
   (![1,2,2,0,0],12579),
   (![2,1,2,0,0],12579),
   (![2,2,1,0,0],12579),
   (![1,2,2,1,0],25017),
   (![2,1,2,1,0],25017),
   (![2,2,1,1,0],25017)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_311_13121 : List (ExchangeRow 5) :=
  [(![0,4,1,3,2],![0,2,4,3,1],[0,177646,139024,218367,243054,84975,218367,0,134664,160200,173303,173303,43775,0,0,0,173303,0,217979,0,173303,0,217979,0,0,173303,0,0,0,0,0,0]),
   (![0,4,2,3,1],![0,4,2,3,1],[0,57745,57745,0,84975,243054,0,0,173303,173303,134664,160200,0,130816,0,14016,173303,0,217979,0,173303,0,217979,0,0,173303,32832,0,0,0,32832,0]),
   (![1,4,0,3,2],![2,0,4,3,1],[0,107895,192904,247551,243054,57745,218367,0,134664,160200,57745,217979,43775,0,0,0,173303,0,217979,0,173303,0,217979,0,0,173303,0,0,0,0,0,0]),
   (![1,4,2,3,0],![4,0,2,3,1],[0,173303,173303,0,84975,57745,0,0,173303,173303,57745,217979,0,130816,0,32832,173303,0,217979,0,173303,0,217979,0,0,173303,32832,0,0,0,32832,0]),
   (![2,4,0,3,1],![2,4,0,3,1],[0,7697,107895,113510,57745,243054,148838,0,57745,217979,134664,160200,148838,0,0,0,173303,0,217979,0,173303,0,217979,0,0,173303,0,0,0,0,0,0]),
   (![2,4,1,3,0],![4,2,0,3,1],[0,84975,200329,148838,57745,84975,148838,0,57745,217979,173303,173303,148838,0,0,0,173303,0,217979,0,173303,0,217979,0,0,173303,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_311_13121_valid : Packet (![3,1,1] : Fin 3 → ℕ) 6 terms2111_311_13121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_311_13121_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({1} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![3,4,5,6,1] terms2111_311_13121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_311_13121_valid :
    ChecksRows ![3,4,5,6,1] terms2111_311_13121 [2,1,3,2] exchanges2111_311_13121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 13121 on (2,1,1,1). -/
theorem marked2111_311_13121 : MarkedEntry tinyShape2111 tinyContent311 ![0,2,0,1,0] := by
  refine marked_of_table (A := exchanges2111_311_13121) tinyEdges2111 tinyLabels2111
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![0,2,0,1,0] ![1,3,4,2,0]
    ?_ ?_ ?_ ?_ terms2111_311_13121_valid ?_ ?_ ?_ ?_ exchanges2111_311_13121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![0,2,0,1,0] : Fin 5 → Fin 3)).1 =
        {1} := by decide
    rw [hd]
    exact terms2111_311_13121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
