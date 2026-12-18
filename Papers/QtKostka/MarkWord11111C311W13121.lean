module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 13121 on diagram (1,1,1,1,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 6.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 13121. -/
def terms11111_311_13121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],194024),
   (![0,0,0,1,0],24253),
   (![0,0,1,0,0],76768),
   (![0,1,0,0,0],76768),
   (![1,0,0,0,0],76768),
   (![0,0,1,1,0],9596),
   (![0,1,0,1,0],9596),
   (![1,0,0,1,0],9596),
   (![0,0,2,0,0],156838),
   (![0,2,0,0,0],156838),
   (![2,0,0,0,0],156838),
   (![0,0,2,1,0],216340),
   (![0,2,0,1,0],216340),
   (![2,0,0,1,0],216340),
   (![0,1,1,0,0],180335),
   (![1,0,1,0,0],180335),
   (![1,1,0,0,0],180335),
   (![0,1,1,1,0],252365),
   (![1,0,1,1,0],252365),
   (![1,1,0,1,0],252365),
   (![0,1,2,0,0],238373),
   (![0,2,1,0,0],238373),
   (![1,0,2,0,0],238373),
   (![1,2,0,0,0],238373),
   (![2,0,1,0,0],238373),
   (![2,1,0,0,0],238373),
   (![0,1,2,1,0],193828),
   (![0,2,1,1,0],193828),
   (![1,0,2,1,0],193828),
   (![1,2,0,1,0],193828),
   (![2,0,1,1,0],193828),
   (![2,1,0,1,0],193828),
   (![0,2,2,0,0],20163),
   (![2,0,2,0,0],20163),
   (![2,2,0,0,0],20163),
   (![0,2,2,1,0],100632),
   (![2,0,2,1,0],100632),
   (![2,2,0,1,0],100632),
   (![1,1,1,0,0],76210),
   (![1,1,1,1,0],75190),
   (![1,1,2,0,0],108170),
   (![1,2,1,0,0],108170),
   (![2,1,1,0,0],108170),
   (![1,1,2,1,0],78929),
   (![1,2,1,1,0],78929),
   (![2,1,1,1,0],78929),
   (![1,2,2,0,0],201264),
   (![2,1,2,0,0],201264),
   (![2,2,1,0,0],201264),
   (![1,2,2,1,0],25158),
   (![2,1,2,1,0],25158),
   (![2,2,1,1,0],25158)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_311_13121 : List (ExchangeRow 5) :=
  [(![0,4,1,3,2],![0,2,4,3,1],[0,230981,246306,244326,77243,30788,244326,0,30788,215790,15394,15394,17510,0,0,0,15394,0,7697,0,15394,0,7697,0,0,15394,0,0,0,0,0,0]),
   (![0,4,2,3,1],![0,4,2,3,1],[0,169949,169949,0,30788,77243,0,0,15394,15394,30788,215790,0,104789,0,204287,15394,0,7697,0,15394,0,7697,0,0,15394,240511,0,0,0,240511,0]),
   (![1,4,0,3,2],![2,0,4,3,1],[0,107895,185275,255180,77243,185275,244326,0,30788,215790,185275,7697,17510,0,0,0,15394,0,7697,0,15394,0,7697,0,0,15394,0,0,0,0,0,0]),
   (![1,4,2,3,0],![4,0,2,3,1],[0,15394,15394,0,30788,185275,0,0,15394,15394,185275,7697,0,104789,0,240511,15394,0,7697,0,15394,0,7697,0,0,15394,240511,0,0,0,240511,0]),
   (![2,4,0,3,1],![2,4,0,3,1],[0,61576,77243,122163,185275,77243,192409,0,185275,7697,30788,215790,192409,0,0,0,15394,0,7697,0,15394,0,7697,0,0,15394,0,0,0,0,0,0]),
   (![2,4,1,3,0],![4,2,0,3,1],[0,30788,169949,192409,185275,30788,192409,0,185275,7697,15394,15394,192409,0,0,0,15394,0,7697,0,15394,0,7697,0,0,15394,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_311_13121_valid : Packet (![3,1,1] : Fin 3 → ℕ) 6 terms11111_311_13121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_311_13121_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({1,3} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({1,3} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![1,2,3,4,5] terms11111_311_13121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_311_13121_valid :
    ChecksRows ![1,2,3,4,5] terms11111_311_13121 [2,1,3,2] exchanges11111_311_13121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 13121 on (1,1,1,1,1). -/
theorem marked11111_311_13121 : MarkedEntry tinyShape11111 tinyContent311 ![0,2,0,1,0] := by
  refine marked_of_table (A := exchanges11111_311_13121) tinyEdges11111 tinyLabels11111
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![0,2,0,1,0] ![1,3,4,2,0]
    ?_ ?_ ?_ ?_ terms11111_311_13121_valid ?_ ?_ ?_ ?_ exchanges11111_311_13121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![0,2,0,1,0] : Fin 5 → Fin 3)).1 =
        {1,3} := by decide
    rw [hd]
    exact terms11111_311_13121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
