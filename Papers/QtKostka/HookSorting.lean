module

public import Papers.QtKostka.HookColumns
import Mathlib.Tactic.FinCases

/-!
# The recorded word and the two exchanges

Determine the row-order index of each cell of (3,1) and hence the
word of column numbers. Evaluate the original leftmost algorithm.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Block starts agree whenever the displayed content agrees. -/
theorem relabel_blockStart (h : List.ofFn α = List.ofFn β) (f : ℕ → ℕ)
    (hf : ∀ a, blockStart α a = f a.val) (a : Fin l) : blockStart β a = f a.val := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  exact hf a

/-- The columns in row order, read from the actual cells. -/
theorem hook_sortingWord (i : Fin 4) :
    (sortingWord shape31 i).val = ![0,1,2,0] i := by
  obtain ⟨u,rfl⟩ := (rowPositions shape31).surjective i
  obtain ⟨j,rfl⟩ := (reading shape31).surjective u
  have hb := relabel_blockStart content31_rows (fun a => if a = 0 then 0 else 3) (by decide)
  have he : rowIndex (reading shape31 j) = (![3,0,1,2] : Fin 4 → Fin 4) j := by
    apply Fin.ext
    rw [rowIndex_val, hb]
    change (if rowAt shape31 j = 0 then 0 else 3) + colAt shape31 j = _
    rw [(cells31 j).1, (cells31 j).2]
    fin_cases j <;> decide
  change (sortingWord shape31 (rowIndex (reading shape31 j))).val = _
  rw [sortingWord_at]
  change colAt shape31 j = (![0,1,2,0] : Fin 4 → ℕ) (rowIndex (reading shape31 j))
  rw [he, (cells31 j).2]
  fin_cases j <;> decide

/-- The same word on a displayed three-letter alphabet. -/
theorem hook_sortingWord_cast :
    sortingWord shape31 = Fin.cast (alphabetSize_eq content211_rows) ∘ ![0,1,2,0] := by
  funext i
  apply Fin.ext
  rw [hook_sortingWord]
  fin_cases i <;> rfl

/-- The exchange list is preserved by an identical alphabet reindexing. -/
theorem leftmostSteps_cast (h : k = l) (w : Fin n → Fin k) :
    leftmostSteps (Fin.cast h ∘ w) = leftmostSteps w := by
  subst l
  rfl

/-- The complete trace 1231 to 1213 to 1123, with positions 3 then 2 recorded. -/
theorem hook_sorting :
    sortingSteps shape31 = [2,1] ∧
      swapAdjacentPositions 2 (![0,1,2,0] : Fin 4 → Fin 3) = ![0,1,0,2] ∧
      swapAdjacentPositions 1 (![0,1,0,2] : Fin 4 → Fin 3) = ![0,0,1,2] := by
  rw [sortingSteps, hook_sortingWord_cast, leftmostSteps_cast]
  decide

end LeanSF.QtKostka
