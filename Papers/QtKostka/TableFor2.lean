module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (2)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (2), positions and refinements. -/
def entries2 : List (TableEntry 2 1) :=
  [(![0,0],![1,0],![0,1])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries2_full : FullTable (![2] : Fin 1 → ℕ) entries2 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
