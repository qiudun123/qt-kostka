module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Content table for (1)

Entries are zero-based. Each displayed position list is read in decreasing
standard order. The last vector gives one possible refinement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Words of content (1), positions and refinements. -/
def entries1 : List (TableEntry 1 1) :=
  [(![0],![0],![0])]

/-- Exact multiplicities, uniqueness and the multinomial count. -/
theorem entries1_full : FullTable (![1] : Fin 1 → ℕ) entries1 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold IsWeakComposition
    decide
  · unfold HasContent
    apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
