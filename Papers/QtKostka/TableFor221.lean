module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (2,2,1)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (2,2,1), positions and refinements. -/
def entries221 : List (TableEntry 5 3) :=
  [(![2,1,1,0,0],![0,2,1,4,3],![4,2,3,0,1]),
   (![2,1,0,1,0],![0,3,1,4,2],![4,2,0,3,1]),
   (![2,0,1,1,0],![0,3,2,4,1],![4,0,2,3,1]),
   (![2,1,0,0,1],![0,4,1,3,2],![4,2,0,1,3]),
   (![2,0,1,0,1],![0,4,2,3,1],![4,0,2,1,3]),
   (![2,0,0,1,1],![0,4,3,2,1],![4,0,1,2,3]),
   (![1,2,1,0,0],![1,2,0,4,3],![2,4,3,0,1]),
   (![1,2,0,1,0],![1,3,0,4,2],![2,4,0,3,1]),
   (![0,2,1,1,0],![1,3,2,4,0],![0,4,2,3,1]),
   (![1,2,0,0,1],![1,4,0,3,2],![2,4,0,1,3]),
   (![0,2,1,0,1],![1,4,2,3,0],![0,4,2,1,3]),
   (![0,2,0,1,1],![1,4,3,2,0],![0,4,1,2,3]),
   (![1,1,2,0,0],![2,1,0,4,3],![2,3,4,0,1]),
   (![1,0,2,1,0],![2,3,0,4,1],![2,0,4,3,1]),
   (![0,1,2,1,0],![2,3,1,4,0],![0,2,4,3,1]),
   (![1,0,2,0,1],![2,4,0,3,1],![2,0,4,1,3]),
   (![0,1,2,0,1],![2,4,1,3,0],![0,2,4,1,3]),
   (![0,0,2,1,1],![2,4,3,1,0],![0,1,4,2,3]),
   (![1,1,0,2,0],![3,1,0,4,2],![2,3,0,4,1]),
   (![1,0,1,2,0],![3,2,0,4,1],![2,0,3,4,1]),
   (![0,1,1,2,0],![3,2,1,4,0],![0,2,3,4,1]),
   (![1,0,0,2,1],![3,4,0,2,1],![2,0,1,4,3]),
   (![0,1,0,2,1],![3,4,1,2,0],![0,2,1,4,3]),
   (![0,0,1,2,1],![3,4,2,1,0],![0,1,2,4,3]),
   (![1,1,0,0,2],![4,1,0,3,2],![2,3,0,1,4]),
   (![1,0,1,0,2],![4,2,0,3,1],![2,0,3,1,4]),
   (![0,1,1,0,2],![4,2,1,3,0],![0,2,3,1,4]),
   (![1,0,0,1,2],![4,3,0,2,1],![2,0,1,3,4]),
   (![0,1,0,1,2],![4,3,1,2,0],![0,2,1,3,4]),
   (![0,0,1,1,2],![4,3,2,1,0],![0,1,2,3,4])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries221_full : FullTable (![2,2,1] : Fin 3 → ℕ) entries221 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

/-- Reading the letters with ties broken by decreasing index. -/
theorem entries221_positions : PositionTable entries221 := by
  unfold PositionTable
  apply everyEntry
  decide

end LeanSF.QtKostka
