module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (4,1)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (4,1), positions and refinements. -/
def entries41 : List (TableEntry 5 2) :=
  [(![1,0,0,0,0],![0,4,3,2,1],![4,0,1,2,3]),
   (![0,1,0,0,0],![1,4,3,2,0],![0,4,1,2,3]),
   (![0,0,1,0,0],![2,4,3,1,0],![0,1,4,2,3]),
   (![0,0,0,1,0],![3,4,2,1,0],![0,1,2,4,3]),
   (![0,0,0,0,1],![4,3,2,1,0],![0,1,2,3,4])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries41_full : FullTable (![4,1] : Fin 2 → ℕ) entries41 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
