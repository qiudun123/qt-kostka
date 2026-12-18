module

public import Papers.QtKostka.SquareFilling

/-!
# Keys of the square words

The four-letter words here are the ones proved equal to the actual
filling word and replacement word. Key heights use the manuscript numbering.
The second coordinates below are in Fin 4, starting with zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped symmDiff

/-- The first word, written with zero-based letters. -/
def squareV : Fin 4 → Fin 4 := ![1, 2, 0, 1]

/-- The replacement word with zero-based letters. -/
def squareV' : Fin 4 → Fin 4 := ![0, 0, 3, 1]

/-- The original offsets remain fixed for both words. -/
def squareY : Fin 4 → ℤ := ![1, 2, 3, 8]

/-- All four occurrence keys in Example A.8. -/
theorem square_keys (a : Fin 4) :
    wordKey 2 squareY squareV a =
      ![toLex (2, 1), toLex (3, 2), toLex (1, 0), toLex (4, 1)] a := by
  fin_cases a <;> decide

/-- Keys of the replacement word. -/
theorem square_keys_replacement (a : Fin 4) :
    wordKey 2 squareY squareV' a =
      ![toLex (1, 0), toLex (3, 0), toLex (8, 3), toLex (2, 1)] a := by
  fin_cases a <;> decide

/-- The four sets S_a of Example A.11. -/
theorem square_smaller (a : Fin 4) :
    smallerKeys 2 squareY (prefixContent squareV a.val) (squareV a) =
      ![{0}, {0}, ∅, {0}] a := by
  ext i
  rw [mem_smallerKeys]
  fin_cases a <;> fin_cases i <;> decide

/-- The prefix before the last occurrence and the two keys singled out in the text. -/
theorem square_before_last :
    prefixContent squareV 3 = ![1, 1, 1, 0] ∧
    nextKey 2 squareY (prefixContent squareV 3) 0 = toLex (3, 0) ∧
    nextKey 2 squareY (prefixContent squareV 3) 1 = toLex (4, 1) := by
  refine ⟨?_, by decide, by decide⟩
  funext i
  fin_cases i <;> decide

/-- The word has three linear factors in its diagonal. -/
theorem square_wordDegree : wordDegree 2 squareY squareV = 3 := by
  rw [wordDegree, Fin.sum_univ_four]
  simp only [square_smaller]
  decide

/-- This is also the degree of the original filling, as computed from its comparisons. -/
theorem squareT_degree : fillingDegree squareShape squareT = 3 := by
  rw [← fillingWord_degree, squareT_descents, squareShape_width, squareT_offsets, squareT_word]
  exact square_wordDegree

/-- The least key in the symmetric difference is (3,1) in one-based notation. -/
theorem square_least_key :
    let a := contentKeys 2 squareY (wordContent squareV')
    let b := contentKeys 2 squareY (wordContent squareV)
    ∃ h : (a ∆ b).Nonempty, (a ∆ b).min' h = toLex (3, 0) ∧ toLex (3, 0) ∈ a := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  dsimp only
  rw [← image_wordKey, ← image_wordKey, hu]
  simp only [Finset.image_insert, Finset.image_singleton, square_keys_replacement, square_keys]
  decide

/-- The comparison is in the original key order, with no change of offsets. -/
theorem square_word_before : WordBefore 2 squareY squareV' squareV := by
  obtain ⟨h, he, hm⟩ := square_least_key
  exact wordBefore_of_content ⟨h, he.symm ▸ hm⟩

end LeanSF.QtKostka
