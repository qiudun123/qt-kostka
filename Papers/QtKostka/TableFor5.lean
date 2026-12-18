module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (5)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (5), positions and refinements. -/
def entries5 : List (TableEntry 5 1) :=
  [(![0,0,0,0,0],![4,3,2,1,0],![0,1,2,3,4])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries5_full : FullTable (![5] : Fin 1 → ℕ) entries5 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
