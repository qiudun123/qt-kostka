module

public import Papers.QtKostka.ExampleShapes
import Mathlib.Tactic.FinCases

/-!
# The diagram with bottom row of length three and upper row of length two

The five box labels, the two positions admitting descents and
both lower neighbors in Examples 1.7, 1.9 and 2.7.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The length of the first row. -/
theorem shape32_width : width shape32 = 3 := width_of_rows _ _ _ rows32

/-- The five B labels in the order displayed in Example 2.7. -/
theorem shape32_labels (i : Fin 5) :
    boxLabel (reading shape32 i) = ![6, 3, 7, 4, 1] i := by
  rw [boxLabel_at_position, shape32_width]
  simp only [(cells32 _).1, (cells32 _).2]
  fin_cases i <;> decide

/-- Only the two top cells may be descents. -/
theorem shape32_domain : descentDomain shape32 = {0, 1} := by
  ext i
  rw [descentDomain_iff, shape32_width]
  fin_cases i <;> decide

/-- Lower positions r₁ and r₂ are 3 and 4 in one-based notation. -/
theorem shape32_lower (i : Fin 5) : lower shape32 i = ![2, 3, 2, 3, 4] i := by
  by_cases h : i ∈ descentDomain shape32
  · obtain ⟨hr,hc⟩ := lower_spec h
    rw [shape32_domain] at h
    suffices ∀ j : Fin 5, rowAt shape32 i = rowAt shape32 j + 1 →
        colAt shape32 i = colAt shape32 j → j = (![2, 3, 2, 3, 4] : Fin 5 → Fin 5) i from
      this _ hr.symm hc.symm
    simp only [(cells32 _).1, (cells32 _).2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  · rw [lower, dite_eq_right (mt mem_descentDomain.mpr h)]
    rw [shape32_domain] at h
    fin_cases i <;> simp at h ⊢

end LeanSF.QtKostka
