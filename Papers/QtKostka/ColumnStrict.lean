module

public import Papers.QtKostka.IncreasingBlocks

/-!
# The unique column word of strict blocks

Any strictly increasing block has its j-th letter at least j, in
zero-based notation. The column word attains every lower bound.
A different word that dominates it pointwise must change the content.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
  {lam : Nat.Partition n}

/-- In a strictly increasing block a letter is at least its zero-based offset. -/
theorem BlockStrict.offset {w : Fin n → Fin k} (h : BlockStrict β w)
    (hβ : IsWeakComposition n β) (a : Fin l) (j : ℕ) (hj : j < β a) :
    j ≤ (w (blockIndex hβ a j hj)).val := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h' : j < β a := Nat.lt_of_succ_lt hj
    have hh := h a (blockIndex_mem hβ a j h') (blockIndex_mem hβ a _ hj)
      ((blockIndex_lt_iff hβ h' hj).mpr (.inr ⟨rfl,Nat.lt_succ_self j⟩))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h') hh)

/-- Of two pointwise comparable words with the same content neither can be strictly smaller. -/
theorem word_eq_of_le {w v : Fin n → Fin k} (hw : HasContent α w) (hv : HasContent α v)
    (h : ∀ i, w i ≤ v i) : w = v := by
  funext i
  apply le_antisymm (h i)
  by_contra! hi
  let s := Finset.Iic (w i)
  have hsub : (Finset.univ.filter fun j => v j ∈ s) ⊂
      (Finset.univ.filter fun j => w j ∈ s) := by
    constructor
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_Iic.mpr ((h j).trans (Finset.mem_Iic.mp (Finset.mem_filter.mp hj).2))⟩
    · intro hs
      exact hi.not_ge (Finset.mem_Iic.mp (Finset.mem_filter.mp
        (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_Iic.mpr le_rfl⟩))).2)
  exact (Finset.card_lt_card hsub).ne ((count_letters hv s).trans (count_letters hw s).symm)

/-- Successive cells in a given column have strictly increasing row numbers. -/
theorem columnWord_strict (lam : Nat.Partition n) :
    BlockStrict (partitionRow lam.conjugate) (columnWord lam) := by
  intro a i hi j hj hij
  obtain ⟨u,rfl⟩ := (columnPositions lam).surjective i
  obtain ⟨v,rfl⟩ := (columnPositions lam).surjective j
  have hc := (labelBlock_unique (columnIndex_mem u) hi).trans
    (labelBlock_unique (columnIndex_mem v) hj).symm
  change columnWord lam (columnIndex u) < columnWord lam (columnIndex v)
  rw [columnWord_at, columnWord_at]
  exact ((columnIndex_lt_iff u v).mp hij |>.resolve_left hc.not_lt).2

/-- This is the only strict word of row content in the conjugate blocks. -/
theorem columnWord_unique {w : Fin n → Fin (partitionLength lam)}
    (hw : HasContent (partitionRow lam) w) (hs : BlockStrict (partitionRow lam.conjugate) w) :
    w = columnWord lam := by
  symm
  apply word_eq_of_le (columnWord_content lam) hw
  intro i
  obtain ⟨u,rfl⟩ := (columnPositions lam).surjective i
  change columnWord lam (columnIndex u) ≤ w (columnIndex u)
  rw [columnWord_at]
  exact hs.offset (rows_total lam.conjugate) _ _ (row_lt_colLength u)

end LeanSF.QtKostka
