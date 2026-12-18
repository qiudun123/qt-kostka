module

public import Papers.QtKostka.RemainingShape

/-!
# Positions retained under a horizontal extension

The inner diagram contains the cell immediately below every upper
cell in the outer diagram. We transfer positions by their coordinates,
regardless of changes in the reading indices.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m}

/-- Horizontal extension is inclusion together with the condition on lower neighbors. -/
theorem strip_cells_iff :
    HorizontalStrip μ lam ↔ ofPartition μ ≤ ofPartition lam ∧
      ∀ i j, (i+1,j) ∈ ofPartition lam → (i,j) ∈ ofPartition μ := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,j⟩ hp
      exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hp).trans_le (h i).1)
    · intro i j hp
      exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hp).trans_le (h i).2)
  · rintro ⟨hs,hb⟩ i
    constructor
    · exact le_of_not_gt fun hl => (lt_irrefl _)
        (mem_iff_lt_rowLen.mp (hs (mem_iff_lt_rowLen.mpr hl)))
    · exact le_of_not_gt fun hl => (lt_irrefl _)
        (mem_iff_lt_rowLen.mp (hb i _ (mem_iff_lt_rowLen.mpr hl)))

/-- A cell below another in the outer diagram necessarily belongs to the inner shape. -/
theorem strip_lower (h : HorizontalStrip μ lam) {i j : Fin n}
    (hr : rowAt lam i < rowAt lam j) (hc : colAt lam i = colAt lam j) :
    boxAt lam i ∈ ofPartition μ :=
  (strip_cells_iff.mp h).2 _ _
    ((ofPartition lam).up_left_mem hr hc.le (reading lam j).property)

/-- Embedding of the old reading positions in the enlarged diagram. -/
noncomputable def stripIndex (h : HorizontalStrip μ lam) (i : Fin m) : Fin n :=
  (reading lam).symm ⟨boxAt μ i,(strip_cells_iff.mp h).1 (reading μ i).property⟩

/-- The position in the new reading word refers to exactly the original cell. -/
theorem boxAt_stripIndex (h : HorizontalStrip μ lam) (i : Fin m) :
    boxAt lam (stripIndex h i) = boxAt μ i := by
  rw [boxAt, stripIndex, Equiv.apply_symm_apply]

/-- Old positions remain distinct in the new diagram. -/
theorem stripIndex_injective (h : HorizontalStrip μ lam) : Function.Injective (stripIndex h) := by
  intro i j he
  exact boxAt_injective μ (by rw [← boxAt_stripIndex h, ← boxAt_stripIndex h j, he])

/-- Exactly the cells of the old diagram lift from old reading indices. -/
theorem stripIndex_exists (h : HorizontalStrip μ lam) (j : Fin n) :
    boxAt lam j ∈ ofPartition μ ↔ ∃ i, stripIndex h i = j := by
  constructor
  · intro hj
    obtain ⟨i,hi⟩ := exists_boxAt hj
    exact ⟨i,boxAt_injective lam ((boxAt_stripIndex h i).trans hi)⟩
  · rintro ⟨i,rfl⟩
    rw [boxAt_stripIndex]
    exact (reading μ i).property

end LeanSF.QtKostka
