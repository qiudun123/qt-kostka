module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (3)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (3), positions and refinements. -/
def entries3 : List (TableEntry 3 1) :=
  [(![0,0,0],![2,1,0],![0,1,2])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries3_full : FullTable (![3] : Fin 1 → ℕ) entries3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
