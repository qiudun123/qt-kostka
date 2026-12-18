module

public import Papers.QtKostka.WordDegree
public import Papers.QtKostka.EarlierWords
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The two-by-two shape in Examples A.8 and A.11

We compute with the actual partition and its canonical reading equivalence.
The indices of cells and entries are zero-based, while rectangle numbers,
column labels, and the displayed letters of the manuscript are one-based.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram

/-- The partition (2,2) of four. -/
def squareShape : Nat.Partition 4 where
  parts := ([2, 2] : List ℕ)
  parts_pos := by
    intro i hi
    simp at hi
    omega
  parts_sum := by simp

/-- The two actual row lengths. -/
theorem squareShape_rows : (ofPartition squareShape).rowLens = [2, 2] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort (2 ::ₘ ({2} : Multiset ℕ)) (· ≥ ·) = [2, 2]
  rw [Multiset.sort_cons, Multiset.sort_singleton]
  simp

/-- The width used in the word keys. -/
theorem squareShape_width : width squareShape = 2 := by
  have h : 0 < (ofPartition squareShape).rowLens.length := by rw [squareShape_rows]; decide
  rw [width, ← get_rowLens (h := h)]
  simp only [squareShape_rows]
  rfl

/-- There are two rows in the enclosing rectangle. -/
theorem squareShape_height : rectangleHeight squareShape = 2 := by
  rw [rectangleHeight, ← length_rowLens, squareShape_rows]
  rfl

/-- Rectangle numbers at the four reading positions. -/
theorem squareShape_numbers (i : Fin 4) : rectangleNumber squareShape i = i.val + 1 := by
  have h0 := (rectangleNumber_bounds squareShape 0).1
  have h3 := (rectangleNumber_bounds squareShape 3).2
  rw [rectangleSize, squareShape_width, squareShape_height] at h3
  have h01 := rectangleNumber_strict squareShape (by decide : (0 : Fin 4) < 1)
  have h12 := rectangleNumber_strict squareShape (by decide : (1 : Fin 4) < 2)
  have h23 := rectangleNumber_strict squareShape (by decide : (2 : Fin 4) < 3)
  fin_cases i <;> simp <;> omega

/-- Concrete row and column coordinates, derived from the rectangular hull. -/
theorem squareShape_cells (i : Fin 4) :
    rowAt squareShape i = ![1, 1, 0, 0] i ∧ colAt squareShape i = ![0, 1, 0, 1] i := by
  have hr := rowAt_lt_height squareShape i
  have hc := colAt_lt_width squareShape i
  have h := rectangleNumber_balance squareShape i
  rw [squareShape_width] at hc
  rw [squareShape_height] at hr
  rw [squareShape_numbers, rectangleSize, squareShape_width, squareShape_height] at h
  fin_cases i <;> simp at hr hc h ⊢ <;> omega

/-- The two nonbottom positions of the square. -/
theorem squareShape_domain : descentDomain squareShape = {0, 1} := by
  ext i
  rw [descentDomain_iff, squareShape_width]
  fin_cases i <;> decide

/-- Actual lower neighbors, with the fixed-point convention on the bottom row. -/
theorem squareShape_lower (i : Fin 4) : lower squareShape i = ![2, 3, 2, 3] i := by
  by_cases hi : i ∈ descentDomain squareShape
  · have h := rectangleNumber_lower hi
    rw [squareShape_numbers, squareShape_numbers, squareShape_width] at h
    rw [descentDomain_iff, squareShape_width] at hi
    apply Fin.ext
    fin_cases i <;> simp at h hi ⊢ <;> omega
  · have he := mt mem_descentDomain.mpr hi
    rw [lower, dite_eq_right he]
    rw [descentDomain_iff, squareShape_width] at hi
    fin_cases i <;> simp at hi ⊢

/-- Read a column label using the same finite reading indices as the examples. -/
theorem boxLabel_at_position {n : ℕ} (μ : Nat.Partition n) (i : Fin n) :
    boxLabel (reading μ i) =
      (∑ j : Fin n, if colAt μ i < colAt μ j ∨
        colAt μ i = colAt μ j ∧ rowAt μ i ≤ rowAt μ j then 1 else 0) +
        (width μ - 1 - colAt μ i) := by
  rw [boxLabel, labelPrefix, Finset.card_filter, ← Equiv.sum_comp (reading μ)]
  rfl

/-- The vector B in Example A.11. -/
theorem squareShape_labels (i : Fin 4) :
    boxLabel (reading squareShape i) = ![4, 1, 5, 2] i := by
  rw [boxLabel_at_position, squareShape_width]
  simp only [(squareShape_cells _).1, (squareShape_cells _).2]
  fin_cases i <;> decide

end LeanSF.QtKostka
