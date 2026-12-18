module

public import Papers.QtKostka.HookFigure
public import Papers.QtKostka.TableauAssignment
import Mathlib.Tactic.FinCases

/-!
# The four partitions starting the degree-five example

The decreasing lexicographic order uses the actual row lengths
with trailing zeros. An earlier shape must have first part at least
three, which leaves at most two cells to classify.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The partition with one part of size five. -/
def shape5 : Nat.Partition 5 := Nat.Partition.indiscrete 5

/-- Its row list. -/
theorem rows5 : (ofPartition shape5).rowLens = [5] := by
  rw [shape5, rowLens_ofPartition_eq_sort_parts, Nat.Partition.indiscrete_parts (by decide),
    Multiset.sort_singleton]

/-- Read a padded row from the verified list, including indices outside the list. -/
theorem key_from_rows (lam : Nat.Partition n) (s : List ℕ)
    (h : (ofPartition lam).rowLens = s) :
    shapeKey lam = toLex (fun i : Fin n => s[i.val]?.getD 0) := by
  subst s
  apply congrArg toLex
  funext i
  by_cases hi : i.val < (ofPartition lam).rowLens.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some, get_rowLens]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
    rw [length_rowLens] at hi
    exact partitionPaddedRow_eq_zero _ (Nat.le_of_not_gt hi)

/-- The lexicographic key of (5). -/
theorem key5 : shapeKey shape5 = toLex ![5,0,0,0,0] := by
  rw [key_from_rows _ _ rows5]
  apply congrArg toLex
  funext i
  fin_cases i <;> rfl

/-- The lexicographic key of (4,1). -/
theorem key41 : shapeKey shape41 = toLex ![4,1,0,0,0] := by
  rw [key_from_rows _ _ rows41]
  apply congrArg toLex
  funext i
  fin_cases i <;> rfl

/-- The lexicographic key of (3,2). -/
theorem key32 : shapeKey shape32 = toLex ![3,2,0,0,0] := by
  rw [key_from_rows _ _ rows32]
  apply congrArg toLex
  funext i
  fin_cases i <;> rfl

/-- The lexicographic key of (3,1,1). -/
theorem key311 : shapeKey shape311 = toLex ![3,1,1,0,0] := by
  rw [key_from_rows _ _ rows311]
  apply congrArg toLex
  funext i
  fin_cases i <;> rfl

/-- The successive strict comparisons in decreasing order, stated as a chain. -/
theorem example_shape_order :
    shapeKey shape311 < shapeKey shape32 ∧ shapeKey shape32 < shapeKey shape41 ∧
    shapeKey shape41 < shapeKey shape5 := by
  rw [key311,key32,key41,key5]
  refine ⟨⟨1,?_,(by decide : (1 : ℕ) < 2)⟩,
    ⟨0,fun j h => (Fin.not_lt_zero _ h).elim,(by decide : (3 : ℕ) < 4)⟩,
    ⟨0,fun j h => (Fin.not_lt_zero _ h).elim,(by decide : (4 : ℕ) < 5)⟩⟩
  intro j hj
  have he : j = 0 := by omega
  subst j
  rfl

end LeanSF.QtKostka
