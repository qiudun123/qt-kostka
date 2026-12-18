module

public import Papers.QtKostka.LabelBlocks
public import Papers.QtKostka.Diagram
public import SymmetricFunctions.Core.Bases

/-!
# The row and column blocks of a partition

We use the actual positive rows of the library partition and of its
conjugate. Offsets are measured from zero, as are the positions and the
letters in both reading words of the sorting construction.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram

variable {n : ℕ} {lam : Nat.Partition n}

/-- The actual row sequence is a weak composition of the required size. -/
theorem rows_total (lam : Nat.Partition n) : IsWeakComposition n (partitionRow lam) :=
  partitionRow_sum lam

/-- Length of the conjugate partition equals the number of columns. -/
theorem conjugate_length (lam : Nat.Partition n) :
    partitionLength lam.conjugate = width lam := by
  simp only [partitionLength, Nat.Partition.conjugate, ofPartition_toPartition,
    colLen_transpose, width]

/-- The row containing the given cell. -/
def cellRow (u : Cell lam) : Fin (partitionLength lam) :=
  ⟨u.val.1, mem_iff_lt_colLen.mp
    ((ofPartition lam).up_left_mem le_rfl (Nat.zero_le _) u.property)⟩

/-- The column containing the same cell, indexed by a row of the conjugate. -/
def cellColumn (u : Cell lam) : Fin (partitionLength lam.conjugate) :=
  ⟨u.val.2, (col_lt_width u).trans_eq (conjugate_length lam).symm⟩

/-- The rows of the transpose have the original column heights. -/
theorem conjugate_row (lam : Nat.Partition n) (j : Fin (partitionLength lam.conjugate)) :
    partitionRow lam.conjugate j = (ofPartition lam).colLen j.val := by
  simp only [partitionRow, Nat.Partition.conjugate, ofPartition_toPartition, rowLen_transpose]

/-- The column index within a row fits its length. -/
theorem column_lt_rowLength (u : Cell lam) :
    (cellColumn u).val < partitionRow lam (cellRow u) :=
  mem_iff_lt_rowLen.mp u.property

/-- The row index within a column fits its height. -/
theorem row_lt_colLength (u : Cell lam) :
    (cellRow u).val < partitionRow lam.conjugate (cellColumn u) := by
  rw [conjugate_row]
  exact mem_iff_lt_colLen.mp u.property

/-- The row and column of a cell uniquely determine it. -/
theorem cell_ext {u v : Cell lam} (hr : cellRow u = cellRow v) (hc : cellColumn u = cellColumn v) :
    u = v := Subtype.ext (Prod.ext (congrArg Fin.val hr) (congrArg Fin.val hc))

/-- The standard label at a specified offset of any given block. -/
def blockIndex {k : ℕ} {α : Fin k → ℕ} (hα : IsWeakComposition n α)
    (a : Fin k) (j : ℕ) (hj : j < α a) : Fin n :=
  ⟨blockStart α a + j, (Nat.add_lt_add_left hj _).trans_le
    ((blockEnd_eq α a).symm.trans_le (blockEnd_le hα a))⟩

/-- The offset construction stays in its block. -/
theorem blockIndex_mem {k : ℕ} {α : Fin k → ℕ} (hα : IsWeakComposition n α)
    (a : Fin k) (j : ℕ) (hj : j < α a) : blockIndex hα a j hj ∈ labelBlock n α a := by
  rw [mem_labelBlock, blockEnd_eq]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩

/-- Labels compare first by block and then by the offsets within the block. -/
theorem blockIndex_lt_iff {k : ℕ} {α : Fin k → ℕ} (hα : IsWeakComposition n α)
    {a b : Fin k} {i j : ℕ} (hi : i < α a) (hj : j < α b) :
    blockIndex hα a i hi < blockIndex hα b j hj ↔ a < b ∨ a = b ∧ i < j := by
  rcases lt_trichotomy a b with h | h | h
  · exact iff_of_true (labelBlock_lt h (blockIndex_mem _ _ _ _) (blockIndex_mem _ _ _ _))
      (.inl h)
  · subst b
    simp only [Fin.lt_def, blockIndex, Nat.add_lt_add_iff_left, lt_self_iff_false, false_or,
      true_and]
  · refine iff_of_false (labelBlock_lt h (blockIndex_mem _ _ _ _) (blockIndex_mem _ _ _ _)).not_gt ?_
    exact fun he => he.elim h.not_gt (fun e => h.ne e.1.symm)

end LeanSF.QtKostka
