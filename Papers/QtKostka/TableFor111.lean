module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (1,1,1)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (1,1,1), positions and refinements. -/
def entries111 : List (TableEntry 3 3) :=
  [(![2,1,0],![0,1,2],![2,1,0]),
   (![2,0,1],![0,2,1],![2,0,1]),
   (![1,2,0],![1,0,2],![1,2,0]),
   (![0,2,1],![1,2,0],![0,2,1]),
   (![1,0,2],![2,0,1],![1,0,2]),
   (![0,1,2],![2,1,0],![0,1,2])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries111_full : FullTable (![1,1,1] : Fin 3 → ℕ) entries111 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
