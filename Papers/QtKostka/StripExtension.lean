module

public import Papers.QtKostka.StripEmbedding

/-!
# Extending by the last letter

A prescribed horizontal strip can only be filled one way using the
largest letter. The old positions recover the initial word and the
row and column inequalities are preserved in both directions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {u : Fin m → Fin k}

/-- Insert the last letter in the new cells and keep all previous letters. -/
noncomputable def stripWord (h : HorizontalStrip μ lam) (u : Fin m → Fin k) :
    Fin n → Fin (k+1) := fun j =>
  if hj : ∃ i, stripIndex h i = j then (u hj.choose).castSucc else Fin.last k

/-- Entry at a retained box. -/
theorem stripWord_inside (h : HorizontalStrip μ lam) (u : Fin m → Fin k) (i : Fin m) :
    stripWord h u (stripIndex h i) = (u i).castSucc := by
  have hi : ∃ a, stripIndex h a = stripIndex h i := ⟨i,rfl⟩
  rw [stripWord, dite_eq_left hi, stripIndex_injective h hi.choose_spec]

/-- Entry at a new box. -/
theorem stripWord_outside (h : HorizontalStrip μ lam) (u : Fin m → Fin k) {j : Fin n}
    (hj : boxAt lam j ∉ ofPartition μ) : stripWord h u j = Fin.last k :=
  dite_eq_right (mt (stripIndex_exists h j).mpr hj)

/-- Moving an old cell preserves the row. -/
theorem stripIndex_row (h : HorizontalStrip μ lam) (i : Fin m) :
    rowAt lam (stripIndex h i) = rowAt μ i := congrArg Prod.fst (boxAt_stripIndex h i)

/-- Moving an old cell preserves the column. -/
theorem stripIndex_col (h : HorizontalStrip μ lam) (i : Fin m) :
    colAt lam (stripIndex h i) = colAt μ i := congrArg Prod.snd (boxAt_stripIndex h i)

/-- Semistandardness is both preserved and reflected by the extension. -/
theorem stripWord_semistandard (h : HorizontalStrip μ lam) :
    SemistandardWord lam (stripWord h u) ↔ SemistandardWord μ u := by
  constructor
  · rintro ⟨hr,hc⟩
    constructor
    · intro i j he hl
      have ht := hr (i := stripIndex h i) (j := stripIndex h j)
        (by rw [stripIndex_row, stripIndex_row, he]) (by rwa [stripIndex_col, stripIndex_col])
      rwa [stripWord_inside, stripWord_inside, Fin.castSucc_le_castSucc_iff] at ht
    · intro i j hl he
      have ht := hc (i := stripIndex h i) (j := stripIndex h j)
        (by rwa [stripIndex_row, stripIndex_row]) (by rw [stripIndex_col, stripIndex_col, he])
      rwa [stripWord_inside, stripWord_inside, Fin.castSucc_lt_castSucc_iff] at ht
  rintro ⟨hr,hc⟩
  constructor
  · intro i j he hl
    by_cases hj : boxAt lam j ∈ ofPartition μ
    · have hi : boxAt lam i ∈ ofPartition μ := (ofPartition μ).up_left_mem he.le hl.le hj
      obtain ⟨a,rfl⟩ := (stripIndex_exists h i).mp hi
      obtain ⟨b,rfl⟩ := (stripIndex_exists h j).mp hj
      rw [stripIndex_row, stripIndex_row] at he
      rw [stripIndex_col, stripIndex_col] at hl
      rw [stripWord_inside, stripWord_inside, Fin.castSucc_le_castSucc_iff]
      exact hr he hl
    rw [stripWord_outside h u hj]
    exact Fin.le_last _
  · intro i j hl he
    obtain ⟨a,rfl⟩ := (stripIndex_exists h i).mp (strip_lower h hl he)
    by_cases hj : boxAt lam j ∈ ofPartition μ
    · obtain ⟨b,rfl⟩ := (stripIndex_exists h j).mp hj
      rw [stripIndex_row, stripIndex_row] at hl
      rw [stripIndex_col, stripIndex_col] at he
      rw [stripWord_inside, stripWord_inside, Fin.castSucc_lt_castSucc_iff]
      exact hc hl he
    rw [stripWord_inside, stripWord_outside h u hj]
    exact Fin.castSucc_lt_last _

end LeanSF.QtKostka
