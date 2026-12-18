module

public import Papers.QtKostka.SmallShapes4
import Mathlib.Tactic.FinCases

/-!
# Column words of size 4 in mixed fibers

The exchange order is derived from the actual partition, including the leftmost tie rule.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Column heights for (2,1,1), verified from the reading bijection. -/
theorem tinyConj211 : List.ofFn (![3,1] : Fin 2 → ℕ) = List.ofFn (partitionRow tinyShape211.conjugate) := by
  have hl : partitionLength tinyShape211.conjugate = 2 := (conjugate_length _).trans tinyWidth211
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn,hl]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn,conjugateRow_count]
    simp only [(tinyCells211 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 2, (![3,1] : Fin 2 → ℕ) a =
        ∑ j : Fin 4, if (![0,0,0,1] : Fin 4 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Sorting the row-by-row column word of (2,1,1) by the prescribed rule. -/
theorem tinySort211 : sortingSteps tinyShape211 = [1,2] := by
  have hv (i : Fin 4) : (sortingWord tinyShape211 i).val = ![0,1,0,0] i := by
    obtain ⟨v,rfl⟩ := (rowPositions tinyShape211).surjective i
    obtain ⟨j,rfl⟩ := (reading tinyShape211).surjective v
    have hb := relabel_blockStart tinyContent211 (fun x => if x = 0 then 0 else if x = 1 then 2 else 3) (by decide)
    have he : rowIndex (reading tinyShape211 j) = (![3,2,0,1] : Fin 4 → Fin 4) j := by
      apply Fin.ext
      rw [rowIndex_val,hb]
      change (if rowAt tinyShape211 j = 0 then 0 else if rowAt tinyShape211 j = 1 then 2 else 3) + colAt tinyShape211 j = _
      rw [(tinyCells211 j).1,(tinyCells211 j).2]
      fin_cases j <;> decide
    change (sortingWord tinyShape211 (rowIndex (reading tinyShape211 j))).val = _
    rw [sortingWord_at]
    change colAt tinyShape211 j = (![0,1,0,0] : Fin 4 → ℕ) (rowIndex (reading tinyShape211 j))
    rw [he,(tinyCells211 j).2]
    fin_cases j <;> decide
  have hw : sortingWord tinyShape211 = Fin.cast (alphabetSize_eq tinyConj211) ∘ ![0,1,0,0] := by
    funext i
    apply Fin.ext
    rw [hv]
    fin_cases i <;> rfl
  rw [sortingSteps,hw,leftmostSteps_cast]
  decide

/-- Column heights for (2,2), verified from the reading bijection. -/
theorem tinyConj22 : List.ofFn (![2,2] : Fin 2 → ℕ) = List.ofFn (partitionRow squareShape.conjugate) := by
  have hl : partitionLength squareShape.conjugate = 2 := (conjugate_length _).trans tinyWidth22
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn,hl]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn,conjugateRow_count]
    simp only [(tinyCells22 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 2, (![2,2] : Fin 2 → ℕ) a =
        ∑ j : Fin 4, if (![0,1,0,1] : Fin 4 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Sorting the row-by-row column word of (2,2) by the prescribed rule. -/
theorem tinySort22 : sortingSteps squareShape = [1] := by
  have hv (i : Fin 4) : (sortingWord squareShape i).val = ![0,1,0,1] i := by
    obtain ⟨v,rfl⟩ := (rowPositions squareShape).surjective i
    obtain ⟨j,rfl⟩ := (reading squareShape).surjective v
    have hb := relabel_blockStart tinyContent22 (fun x => if x = 0 then 0 else 2) (by decide)
    have he : rowIndex (reading squareShape j) = (![2,3,0,1] : Fin 4 → Fin 4) j := by
      apply Fin.ext
      rw [rowIndex_val,hb]
      change (if rowAt squareShape j = 0 then 0 else 2) + colAt squareShape j = _
      rw [(tinyCells22 j).1,(tinyCells22 j).2]
      fin_cases j <;> decide
    change (sortingWord squareShape (rowIndex (reading squareShape j))).val = _
    rw [sortingWord_at]
    change colAt squareShape j = (![0,1,0,1] : Fin 4 → ℕ) (rowIndex (reading squareShape j))
    rw [he,(tinyCells22 j).2]
    fin_cases j <;> decide
  have hw : sortingWord squareShape = Fin.cast (alphabetSize_eq tinyConj22) ∘ ![0,1,0,1] := by
    funext i
    apply Fin.ext
    rw [hv]
    fin_cases i <;> rfl
  rw [sortingSteps,hw,leftmostSteps_cast]
  decide

end LeanSF.QtKostka
