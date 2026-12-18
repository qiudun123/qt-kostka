module

public import Papers.QtKostka.SmallShapes5
import Mathlib.Tactic.FinCases

/-!
# Column words of size 5 in mixed fibers

The exchange order is derived from the actual partition, including the leftmost tie rule.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Column heights for (2,1,1,1), verified from the reading bijection. -/
theorem tinyConj2111 : List.ofFn (![4,1] : Fin 2 → ℕ) = List.ofFn (partitionRow tinyShape2111.conjugate) := by
  have hl : partitionLength tinyShape2111.conjugate = 2 := (conjugate_length _).trans tinyWidth2111
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn,hl]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn,conjugateRow_count]
    simp only [(tinyCells2111 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 2, (![4,1] : Fin 2 → ℕ) a =
        ∑ j : Fin 5, if (![0,0,0,0,1] : Fin 5 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Sorting the row-by-row column word of (2,1,1,1) by the prescribed rule. -/
theorem tinySort2111 : sortingSteps tinyShape2111 = [1,2,3] := by
  have hv (i : Fin 5) : (sortingWord tinyShape2111 i).val = ![0,1,0,0,0] i := by
    obtain ⟨v,rfl⟩ := (rowPositions tinyShape2111).surjective i
    obtain ⟨j,rfl⟩ := (reading tinyShape2111).surjective v
    have hb := relabel_blockStart tinyContent2111 (fun x => if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 3 else 4) (by decide)
    have he : rowIndex (reading tinyShape2111 j) = (![4,3,2,0,1] : Fin 5 → Fin 5) j := by
      apply Fin.ext
      rw [rowIndex_val,hb]
      change (if rowAt tinyShape2111 j = 0 then 0 else if rowAt tinyShape2111 j = 1 then 2 else if rowAt tinyShape2111 j = 2 then 3 else 4) + colAt tinyShape2111 j = _
      rw [(tinyCells2111 j).1,(tinyCells2111 j).2]
      fin_cases j <;> decide
    change (sortingWord tinyShape2111 (rowIndex (reading tinyShape2111 j))).val = _
    rw [sortingWord_at]
    change colAt tinyShape2111 j = (![0,1,0,0,0] : Fin 5 → ℕ) (rowIndex (reading tinyShape2111 j))
    rw [he,(tinyCells2111 j).2]
    fin_cases j <;> decide
  have hw : sortingWord tinyShape2111 = Fin.cast (alphabetSize_eq tinyConj2111) ∘ ![0,1,0,0,0] := by
    funext i
    apply Fin.ext
    rw [hv]
    fin_cases i <;> rfl
  rw [sortingSteps,hw,leftmostSteps_cast]
  decide

/-- Column heights for (2,2,1), verified from the reading bijection. -/
theorem tinyConj221 : List.ofFn (![3,2] : Fin 2 → ℕ) = List.ofFn (partitionRow tinyShape221.conjugate) := by
  have hl : partitionLength tinyShape221.conjugate = 2 := (conjugate_length _).trans tinyWidth221
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn,hl]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn,conjugateRow_count]
    simp only [(tinyCells221 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 2, (![3,2] : Fin 2 → ℕ) a =
        ∑ j : Fin 5, if (![0,0,1,0,1] : Fin 5 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Sorting the row-by-row column word of (2,2,1) by the prescribed rule. -/
theorem tinySort221 : sortingSteps tinyShape221 = [1,3,2] := by
  have hv (i : Fin 5) : (sortingWord tinyShape221 i).val = ![0,1,0,1,0] i := by
    obtain ⟨v,rfl⟩ := (rowPositions tinyShape221).surjective i
    obtain ⟨j,rfl⟩ := (reading tinyShape221).surjective v
    have hb := relabel_blockStart tinyContent221 (fun x => if x = 0 then 0 else if x = 1 then 2 else 4) (by decide)
    have he : rowIndex (reading tinyShape221 j) = (![4,2,3,0,1] : Fin 5 → Fin 5) j := by
      apply Fin.ext
      rw [rowIndex_val,hb]
      change (if rowAt tinyShape221 j = 0 then 0 else if rowAt tinyShape221 j = 1 then 2 else 4) + colAt tinyShape221 j = _
      rw [(tinyCells221 j).1,(tinyCells221 j).2]
      fin_cases j <;> decide
    change (sortingWord tinyShape221 (rowIndex (reading tinyShape221 j))).val = _
    rw [sortingWord_at]
    change colAt tinyShape221 j = (![0,1,0,1,0] : Fin 5 → ℕ) (rowIndex (reading tinyShape221 j))
    rw [he,(tinyCells221 j).2]
    fin_cases j <;> decide
  have hw : sortingWord tinyShape221 = Fin.cast (alphabetSize_eq tinyConj221) ∘ ![0,1,0,1,0] := by
    funext i
    apply Fin.ext
    rw [hv]
    fin_cases i <;> rfl
  rw [sortingSteps,hw,leftmostSteps_cast]
  decide

/-- Column heights for (3,1,1), verified from the reading bijection. -/
theorem tinyConj311 : List.ofFn (![3,1,1] : Fin 3 → ℕ) = List.ofFn (partitionRow shape311.conjugate) := by
  have hl : partitionLength shape311.conjugate = 3 := (conjugate_length _).trans tinyWidth311
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn,hl]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn,conjugateRow_count]
    simp only [(tinyCells311 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 3, (![3,1,1] : Fin 3 → ℕ) a =
        ∑ j : Fin 5, if (![0,0,0,1,2] : Fin 5 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Sorting the row-by-row column word of (3,1,1) by the prescribed rule. -/
theorem tinySort311 : sortingSteps shape311 = [2,1,3,2] := by
  have hv (i : Fin 5) : (sortingWord shape311 i).val = ![0,1,2,0,0] i := by
    obtain ⟨v,rfl⟩ := (rowPositions shape311).surjective i
    obtain ⟨j,rfl⟩ := (reading shape311).surjective v
    have hb := relabel_blockStart tinyContent311 (fun x => if x = 0 then 0 else if x = 1 then 3 else 4) (by decide)
    have he : rowIndex (reading shape311 j) = (![4,3,0,1,2] : Fin 5 → Fin 5) j := by
      apply Fin.ext
      rw [rowIndex_val,hb]
      change (if rowAt shape311 j = 0 then 0 else if rowAt shape311 j = 1 then 3 else 4) + colAt shape311 j = _
      rw [(tinyCells311 j).1,(tinyCells311 j).2]
      fin_cases j <;> decide
    change (sortingWord shape311 (rowIndex (reading shape311 j))).val = _
    rw [sortingWord_at]
    change colAt shape311 j = (![0,1,2,0,0] : Fin 5 → ℕ) (rowIndex (reading shape311 j))
    rw [he,(tinyCells311 j).2]
    fin_cases j <;> decide
  have hw : sortingWord shape311 = Fin.cast (alphabetSize_eq tinyConj311) ∘ ![0,1,2,0,0] := by
    funext i
    apply Fin.ext
    rw [hv]
    fin_cases i <;> rfl
  rw [sortingSteps,hw,leftmostSteps_cast]
  decide

/-- Column heights for (3,2), verified from the reading bijection. -/
theorem tinyConj32 : List.ofFn (![2,2,1] : Fin 3 → ℕ) = List.ofFn (partitionRow shape32.conjugate) := by
  have hl : partitionLength shape32.conjugate = 3 := (conjugate_length _).trans tinyWidth32
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn,hl]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn,conjugateRow_count]
    simp only [(tinyCells32 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 3, (![2,2,1] : Fin 3 → ℕ) a =
        ∑ j : Fin 5, if (![0,1,0,1,2] : Fin 5 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Sorting the row-by-row column word of (3,2) by the prescribed rule. -/
theorem tinySort32 : sortingSteps shape32 = [2,1,3] := by
  have hv (i : Fin 5) : (sortingWord shape32 i).val = ![0,1,2,0,1] i := by
    obtain ⟨v,rfl⟩ := (rowPositions shape32).surjective i
    obtain ⟨j,rfl⟩ := (reading shape32).surjective v
    have hb := relabel_blockStart tinyContent32 (fun x => if x = 0 then 0 else 3) (by decide)
    have he : rowIndex (reading shape32 j) = (![3,4,0,1,2] : Fin 5 → Fin 5) j := by
      apply Fin.ext
      rw [rowIndex_val,hb]
      change (if rowAt shape32 j = 0 then 0 else 3) + colAt shape32 j = _
      rw [(tinyCells32 j).1,(tinyCells32 j).2]
      fin_cases j <;> decide
    change (sortingWord shape32 (rowIndex (reading shape32 j))).val = _
    rw [sortingWord_at]
    change colAt shape32 j = (![0,1,2,0,1] : Fin 5 → ℕ) (rowIndex (reading shape32 j))
    rw [he,(tinyCells32 j).2]
    fin_cases j <;> decide
  have hw : sortingWord shape32 = Fin.cast (alphabetSize_eq tinyConj32) ∘ ![0,1,2,0,1] := by
    funext i
    apply Fin.ext
    rw [hv]
    fin_cases i <;> rfl
  rw [sortingSteps,hw,leftmostSteps_cast]
  decide

end LeanSF.QtKostka
