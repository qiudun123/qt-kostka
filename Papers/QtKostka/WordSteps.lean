module

public import Papers.QtKostka.PositionMoves

/-!
# Row permutations after one move

The permutation records the positions of equal letters in increasing
order. The adjacent position transposition on the left of a row
permutation is therefore valid precisely in the unequal case.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α} {i : Fin (n-1)}

/-- The entry at the smaller position after the swap. -/
theorem wordStep_small (i : Fin (n-1)) (w : ContentWords n α) :
    (wordStep i w).val (smallLetter i) = w.val (largeLetter i) := by
  rw [wordStep, positionMove_apply, Equiv.swap_apply_left]

/-- The entry at the larger position after the swap. -/
theorem wordStep_large (i : Fin (n-1)) (w : ContentWords n α) :
    (wordStep i w).val (largeLetter i) = w.val (smallLetter i) := by
  rw [wordStep, positionMove_apply, Equiv.swap_apply_right]

/-- Preceding (63), the new row permutation is obtained by left multiplication. -/
theorem rowPermutation_wordStep (h : w.val (smallLetter i) ≠ w.val (largeLetter i)) :
    rowPermutation (wordStep i w).val = (rowPermutation w.val).trans (positionSwap i) := by
  rw [rowPermutation, rowPermutation, wordStep_val, standardize_swapAdjacentPositions h]
  rfl

/-- Ordinary length drops by one at a strict descent. -/
theorem wordStep_fall (h : w.val (largeLetter i) < w.val (smallLetter i)) :
    ordinaryInversions (wordStep i w).val + 1 = ordinaryInversions w.val :=
  swapAdjacentPositions_inversions h

/-- Ordinary length increases by one at a strict ascent. -/
theorem wordStep_rise (h : w.val (smallLetter i) < w.val (largeLetter i)) :
    ordinaryInversions (wordStep i w).val = ordinaryInversions w.val + 1 := by
  have hh := wordStep_fall (w := wordStep i w) (i := i)
    (by rw [wordStep_large, wordStep_small]; exact h)
  rw [wordStep_twice] at hh
  exact hh.symm

/-- If the two letters agree then their adjacent positions occur in the same row. -/
theorem standardize_internal (h : w.val (smallLetter i) = w.val (largeLetter i)) :
    ∃ a, standardize w.val (smallLetter i) ∈ labelBlock n α a ∧
      standardize w.val (largeLetter i) ∈ labelBlock n α a := by
  have he := refinement_iff_mem.mp (standardize_refines w.property)
  exact ⟨_,he _,by rw [h]; exact he _⟩

/-- While the letters are equal the word and its length do not change. -/
theorem wordStep_equal (h : w.val (smallLetter i) = w.val (largeLetter i)) :
    wordStep i w = w := positionMove_eq h

end LeanSF.QtKostka
