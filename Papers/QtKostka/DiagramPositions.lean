module

public import Papers.QtKostka.PartitionBlocks

/-!
# Row-major and column-major positions

Each map sends a cell to the sum of the previous lengths plus its local
coordinate. These orders have the bottom row and leftmost column first.
The top-to-bottom reading order used for the shape μ is a different map.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam : Nat.Partition n}

/-- The label of a cell when rows are read successively. -/
def rowIndex (u : Cell lam) : Fin n :=
  blockIndex (rows_total lam) (cellRow u) (cellColumn u).val (column_lt_rowLength u)

/-- The label of a cell when columns are read successively. -/
def columnIndex (u : Cell lam) : Fin n :=
  blockIndex (rows_total lam.conjugate) (cellColumn u) (cellRow u).val (row_lt_colLength u)

/-- Formula for the position in the row word. -/
theorem rowIndex_val (u : Cell lam) :
    (rowIndex u).val = blockStart (partitionRow lam) (cellRow u) + u.val.2 := rfl

/-- Formula for the position in the column word. -/
theorem columnIndex_val (u : Cell lam) :
    (columnIndex u).val = blockStart (partitionRow lam.conjugate) (cellColumn u) + u.val.1 := rfl

/-- Membership in the designated row interval. -/
theorem rowIndex_mem (u : Cell lam) :
    rowIndex u ∈ labelBlock n (partitionRow lam) (cellRow u) :=
  blockIndex_mem _ _ _ _

/-- Membership in the designated column interval. -/
theorem columnIndex_mem (u : Cell lam) :
    columnIndex u ∈ labelBlock n (partitionRow lam.conjugate) (cellColumn u) :=
  blockIndex_mem _ _ _ _

/-- The row order is the lexicographic order on row then column. -/
theorem rowIndex_lt_iff (u v : Cell lam) :
    rowIndex u < rowIndex v ↔ cellRow u < cellRow v ∨
      cellRow u = cellRow v ∧ cellColumn u < cellColumn v :=
  blockIndex_lt_iff (rows_total lam) (column_lt_rowLength u) (column_lt_rowLength v)

/-- The column order is the lexicographic order on column then row. -/
theorem columnIndex_lt_iff (u v : Cell lam) :
    columnIndex u < columnIndex v ↔ cellColumn u < cellColumn v ∨
      cellColumn u = cellColumn v ∧ cellRow u < cellRow v :=
  blockIndex_lt_iff (rows_total lam.conjugate) (row_lt_colLength u) (row_lt_colLength v)

/-- Row offsets determine their original cell uniquely. -/
theorem rowIndex_injective (lam : Nat.Partition n) :
    Function.Injective (rowIndex (lam := lam)) := by
  intro u v h
  have hu := rowIndex_mem u
  rw [h] at hu
  have he := labelBlock_unique hu (rowIndex_mem v)
  apply cell_ext he
  have hh := congrArg Fin.val h
  rw [rowIndex_val, rowIndex_val, he] at hh
  exact Fin.ext (Nat.add_left_cancel hh)

/-- Column offsets also determine their original cell uniquely. -/
theorem columnIndex_injective (lam : Nat.Partition n) :
    Function.Injective (columnIndex (lam := lam)) := by
  intro u v h
  have hu := columnIndex_mem u
  rw [h] at hu
  have he := labelBlock_unique hu (columnIndex_mem v)
  have hh := congrArg Fin.val h
  rw [columnIndex_val, columnIndex_val, he] at hh
  exact cell_ext (Fin.ext (Nat.add_left_cancel hh)) he

/-- The row positions enumerate every cell. -/
noncomputable def rowPositions (lam : Nat.Partition n) : Cell lam ≃ Fin n :=
  Equiv.ofBijective rowIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rowIndex_injective lam, (card_cell lam).trans (Fintype.card_fin _).symm⟩)

/-- The column positions enumerate every cell. -/
noncomputable def columnPositions (lam : Nat.Partition n) : Cell lam ≃ Fin n :=
  Equiv.ofBijective columnIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨columnIndex_injective lam, (card_cell lam).trans (Fintype.card_fin _).symm⟩)

end LeanSF.QtKostka
