module

public import Papers.QtKostka.SquareContent
import Mathlib.Tactic.FinCases

/-!
# Data for the upper column of the square

The diagram is self-conjugate. Its column word requires just one swap.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Displayed content of the conjugate partition. -/
theorem conj22_rows : List.ofFn (![2,2] : Fin 2 → ℕ) = List.ofFn (partitionRow squareShape.conjugate) := by
  have hl : partitionLength squareShape.conjugate = 2 :=
    (conjugate_length _).trans (width_of_rows _ _ _ squareShape_rows)
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, hl]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn, conjugateRow_count]
    simp only [(squareShape_cells _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 2, (![2,2] : Fin 2 → ℕ) a =
        ∑ j : Fin 4, if (![0,1,0,1] : Fin 4 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- The sorting word of the square. -/
theorem square_sortingWord (i : Fin 4) :
    (sortingWord squareShape i).val = ![0,1,0,1] i := by
  obtain ⟨u,rfl⟩ := (rowPositions squareShape).surjective i
  obtain ⟨j,rfl⟩ := (reading squareShape).surjective u
  have hb := relabel_blockStart words22_rows (fun a => if a = 0 then 0 else 2) (by decide)
  have he : rowIndex (reading squareShape j) = (![2,3,0,1] : Fin 4 → Fin 4) j := by
    apply Fin.ext
    rw [rowIndex_val, hb]
    change (if rowAt squareShape j = 0 then 0 else 2) + colAt squareShape j = _
    rw [(squareShape_cells j).1, (squareShape_cells j).2]
    fin_cases j <;> decide
  change (sortingWord squareShape (rowIndex (reading squareShape j))).val = _
  rw [sortingWord_at]
  change colAt squareShape j = (![0,1,0,1] : Fin 4 → ℕ) (rowIndex (reading squareShape j))
  rw [he, (squareShape_cells j).2]
  fin_cases j <;> decide

/-- The same word on a displayed two-letter alphabet. -/
theorem square_sortingWord_cast :
    sortingWord squareShape = Fin.cast (alphabetSize_eq conj22_rows) ∘ ![0,1,0,1] := by
  funext i
  apply Fin.ext
  rw [square_sortingWord]
  fin_cases i <;> rfl

/-- The one exchange sorts 1212 into 1122. -/
theorem square_sorting : sortingSteps squareShape = [1] := by
  rw [sortingSteps,square_sortingWord_cast,leftmostSteps_cast]
  decide

end LeanSF.QtKostka
