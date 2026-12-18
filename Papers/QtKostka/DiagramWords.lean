module

public import Papers.QtKostka.DiagramPositions
public import Papers.QtKostka.Standardization

/-!
# The three words of the sorting argument

The word ρ is the concatenation of the initial intervals of the row
lengths. Its column analogue b and the original row-constant word have
the same content. These formulas include the partition of zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam : Nat.Partition n}

/-- For a position in a row block, return its column. This is ρ in Step 2. -/
noncomputable def sortingWord (lam : Nat.Partition n) :
    Fin n → Fin (partitionLength lam.conjugate) :=
  fun i => cellColumn ((rowPositions lam).symm i)

/-- For a position in a column block, return its row. This is b in the proof of 5.4. -/
noncomputable def columnWord (lam : Nat.Partition n) : Fin n → Fin (partitionLength lam) :=
  fun i => cellRow ((columnPositions lam).symm i)

/-- The row word a⁰, with the j-th letter repeated throughout block j. -/
noncomputable def initialWord (lam : Nat.Partition n) : Fin n → Fin (partitionLength lam) :=
  fun i => cellRow ((rowPositions lam).symm i)

/-- The actual entry in a row of ρ. -/
theorem sortingWord_at (u : Cell lam) : sortingWord lam (rowIndex u) = cellColumn u :=
  congrArg cellColumn ((rowPositions lam).symm_apply_apply u)

/-- The actual entry in a column block of b. -/
theorem columnWord_at (u : Cell lam) : columnWord lam (columnIndex u) = cellRow u :=
  congrArg cellRow ((columnPositions lam).symm_apply_apply u)

/-- Every entry in a row block of a⁰ is its block index. -/
theorem initialWord_at (u : Cell lam) : initialWord lam (rowIndex u) = cellRow u :=
  congrArg cellRow ((rowPositions lam).symm_apply_apply u)

/-- Permutation changing row positions into column positions. -/
noncomputable def rowToColumn (lam : Nat.Partition n) : StandardWord n :=
  (rowPositions lam).symm.trans (columnPositions lam)

/-- The two offsets of a cell give the corresponding entries of the permutation. -/
theorem rowToColumn_at (u : Cell lam) : rowToColumn lam (rowIndex u) = columnIndex u :=
  congrArg (columnPositions lam) ((rowPositions lam).symm_apply_apply u)

/-- The inverse offset formula. -/
theorem columnToRow_at (u : Cell lam) : (rowToColumn lam).symm (columnIndex u) = rowIndex u :=
  (rowToColumn lam).symm_apply_eq.mpr (rowToColumn_at u).symm

/-- The permutation of positions refines the column numbers in ρ. -/
theorem sortingWord_refinement (lam : Nat.Partition n) :
    IsRefinement (partitionRow lam.conjugate) (sortingWord lam) (rowToColumn lam) :=
  refinement_iff_mem.mpr fun i => columnIndex_mem ((rowPositions lam).symm i)

/-- The inverse permutation refines the row numbers in b. -/
theorem columnWord_refinement (lam : Nat.Partition n) :
    IsRefinement (partitionRow lam) (columnWord lam) (rowToColumn lam).symm :=
  refinement_iff_mem.mpr fun i => rowIndex_mem ((columnPositions lam).symm i)

/-- The identity word refines a⁰. -/
theorem initialWord_refinement (lam : Nat.Partition n) :
    IsRefinement (partitionRow lam) (initialWord lam) (Equiv.refl _) := by
  apply refinement_iff_mem.mpr
  intro i
  obtain ⟨u, rfl⟩ := (rowPositions lam).surjective i
  change rowIndex u ∈ labelBlock n (partitionRow lam) (initialWord lam (rowIndex u))
  rw [initialWord_at]
  exact rowIndex_mem u

/-- Counting from an actual refinement works for any weak composition. -/
theorem IsRefinement.content {k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}
    (h : IsRefinement α w T) (hα : IsWeakComposition n α) : HasContent α w := by
  rw [← h.underlying_eq hα]
  exact underlyingWord_content _ _

/-- The sorting input has column content. -/
theorem sortingWord_content (lam : Nat.Partition n) :
    HasContent (partitionRow lam.conjugate) (sortingWord lam) :=
  (sortingWord_refinement lam).content (rows_total _)

/-- The distinguished word has row content. -/
theorem columnWord_content (lam : Nat.Partition n) :
    HasContent (partitionRow lam) (columnWord lam) :=
  (columnWord_refinement lam).content (rows_total _)

/-- The initial word also has row content. -/
theorem initialWord_content (lam : Nat.Partition n) :
    HasContent (partitionRow lam) (initialWord lam) :=
  (initialWord_refinement lam).content (rows_total _)

end LeanSF.QtKostka
