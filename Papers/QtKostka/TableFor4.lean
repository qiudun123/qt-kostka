module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (4)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (4), positions and refinements. -/
def entries4 : List (TableEntry 4 1) :=
  [(![0,0,0,0],![3,2,1,0],![0,1,2,3])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries4_full : FullTable (![4] : Fin 1 → ℕ) entries4 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
