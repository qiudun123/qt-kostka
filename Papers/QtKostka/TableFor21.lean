module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (2,1)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (2,1), positions and refinements. -/
def entries21 : List (TableEntry 3 2) :=
  [(![1,0,0],![0,2,1],![2,0,1]),
   (![0,1,0],![1,2,0],![0,2,1]),
   (![0,0,1],![2,1,0],![0,1,2])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries21_full : FullTable (![2,1] : Fin 2 → ℕ) entries21 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
