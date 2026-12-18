module

public import Papers.QtKostka.DiagramWords
public import Papers.QtKostka.CodeBijection

/-!
# Stable ranks of the two diagram words

Within a fixed column the rows are encountered in increasing order, and
within a fixed row the columns are encountered in increasing order. This
realizes the two inverse permutations in the proof of Theorem 5.4.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {lam : Nat.Partition n}

/-- Standardization of ρ is the change from row to column numbering. -/
theorem standardize_sortingWord (lam : Nat.Partition n) :
    standardize (sortingWord lam) = rowToColumn lam := by
  symm
  apply (standardize_unique (sortingWord_content lam) _).mp
  refine ⟨sortingWord_refinement lam, ?_⟩
  intro i j hij he
  obtain ⟨u, rfl⟩ := (rowPositions lam).surjective i
  obtain ⟨v, rfl⟩ := (rowPositions lam).surjective j
  change rowIndex u < rowIndex v at hij
  change sortingWord lam (rowIndex u) = sortingWord lam (rowIndex v) at he
  rw [sortingWord_at, sortingWord_at] at he
  change rowToColumn lam (rowIndex u) < rowToColumn lam (rowIndex v)
  rw [rowToColumn_at, rowToColumn_at, columnIndex_lt_iff]
  exact .inr ⟨he, ((rowIndex_lt_iff u v).mp hij).resolve_right (fun h => h.2.ne he)⟩

/-- Standardization of b is the inverse change of numbering. -/
theorem standardize_columnWord (lam : Nat.Partition n) :
    standardize (columnWord lam) = (rowToColumn lam).symm := by
  symm
  apply (standardize_unique (columnWord_content lam) _).mp
  refine ⟨columnWord_refinement lam, ?_⟩
  intro i j hij he
  obtain ⟨u, rfl⟩ := (columnPositions lam).surjective i
  obtain ⟨v, rfl⟩ := (columnPositions lam).surjective j
  change columnIndex u < columnIndex v at hij
  change columnWord lam (columnIndex u) = columnWord lam (columnIndex v) at he
  rw [columnWord_at, columnWord_at] at he
  change (rowToColumn lam).symm (columnIndex u) < (rowToColumn lam).symm (columnIndex v)
  rw [columnToRow_at, columnToRow_at, rowIndex_lt_iff]
  exact .inr ⟨he, ((columnIndex_lt_iff u v).mp hij).resolve_right (fun h => h.2.ne he)⟩

/-- The original indices in stable sorted order, equivalently the row-reading permutation. -/
noncomputable def rowPermutation (w : Fin n → Fin k) : StandardWord n :=
  (standardize w).symm

/-- For i before j, j precedes i in the row-reading permutation exactly at inversions. -/
theorem rowPermutation_precedes (w : Fin n → Fin k) {i j : Fin n} (h : i < j) :
    (rowPermutation w).symm j < (rowPermutation w).symm i ↔ w j < w i := by
  simp only [rowPermutation, Equiv.symm_symm, standardize_lt, h.not_gt, and_false, or_false]

/-- The two row-reading permutations in the proof of the rank formula are inverse. -/
theorem rowPermutation_inverse (lam : Nat.Partition n) :
    rowPermutation (columnWord lam) = (rowPermutation (sortingWord lam)).symm := by
  rw [rowPermutation, rowPermutation, standardize_columnWord, standardize_sortingWord]

/-- The two positional formulas, one at every cell in the diagram. -/
theorem rowPermutation_offsets (u : Cell lam) :
    rowPermutation (columnWord lam) (rowIndex u) = columnIndex u ∧
    rowPermutation (sortingWord lam) (columnIndex u) = rowIndex u := by
  rw [rowPermutation, rowPermutation, standardize_sortingWord, standardize_columnWord,
    Equiv.symm_symm]
  exact ⟨rowToColumn_at u, columnToRow_at u⟩

/-- The row-constant word gives the identity. -/
theorem standardize_initialWord (lam : Nat.Partition n) :
    standardize (initialWord lam) = Equiv.refl _ :=
  ((standardize_unique (initialWord_content lam) _).mp
    ⟨initialWord_refinement lam, fun _ _ h _ => h⟩).symm

end LeanSF.QtKostka
