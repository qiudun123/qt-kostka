module

public import Papers.QtKostka.WordBlocks
public import Papers.QtKostka.RowColumnRanks
public import Papers.QtKostka.LabelBlocks

/-!
# The word indexing of row-standard tableaux

A permutation obtained by concatenating the rows in order is
row-standard if it increases on each row interval. This definition
works for weak compositions and uses no padded nonempty rows.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Reading the rows of a tableau, with each row strictly increasing. -/
abbrev StandardRows (n : ℕ) (α : Fin k → ℕ) :=
  {T : StandardWord n // BlockStrict α T}

/-- A letter specifies the row of the corresponding entry of the permutation. -/
theorem rowPermutation_letter (w : ContentWords n α) (a : Fin k) (i : Fin n) :
    (rowPermutation w.val).symm i ∈ labelBlock n α a ↔ w.val i = a := by
  have h := refinement_iff_mem.mp (standardize_refines w.property) i
  exact ⟨fun he => labelBlock_unique h he,fun he => he ▸ h⟩

/-- The positions of a given letter appear in increasing order in the row permutation. -/
theorem rowPermutation_strict (w : ContentWords n α) :
    BlockStrict α (rowPermutation w.val) := by
  intro a i hi j hj hij
  have h (b : Fin n) (hb : b ∈ labelBlock n α a) : w.val (rowPermutation w.val b) = a :=
    (rowPermutation_letter w _ _).mp (by rw [Equiv.symm_apply_apply]; exact hb)
  have hs : standardize w.val (rowPermutation w.val i) <
      standardize w.val (rowPermutation w.val j) := by
    simpa only [rowPermutation,Equiv.apply_symm_apply] using hij
  rcases (standardize_lt _ _ _).mp hs with hlt | hlt
  · rw [h _ hi,h _ hj] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact hlt.2

/-- Recovering row indices and then listing rows in order returns the original permutation. -/
theorem rowPermutation_read (ha : IsWeakComposition n α) (T : StandardRows n α) :
    rowPermutation (underlyingWord ha T.val.symm) = T.val := by
  let w := underlyingWord ha T.val.symm
  have hr : IsRefinement α w T.val.symm := underlyingWord_refines ha T.val.symm
  have hi : IncreasingOccurrences w T.val.symm := by
    intro i j hij he
    have hx := refinement_iff_mem.mp hr i
    have hy := refinement_iff_mem.mp hr j
    rw [he] at hx
    by_contra! hn
    have hs := (T.property _).monotoneOn hy hx hn
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hs
    exact hij.not_ge hs
  have ht := (standardize_unique (underlyingWord_content ha T.val.symm) _).mp ⟨hr,hi⟩
  rw [rowPermutation,← ht,Equiv.symm_symm]

/-- The row-standard tableaux of shape α are indexed by all words of content α. -/
noncomputable def standardRowsEquiv (ha : IsWeakComposition n α) :
    ContentWords n α ≃ StandardRows n α where
  toFun w := ⟨rowPermutation w.val,rowPermutation_strict w⟩
  invFun T := ⟨underlyingWord ha T.val.symm,underlyingWord_content ha T.val.symm⟩
  left_inv w := Subtype.ext ((standardize_refines w.property).underlying_eq ha)
  right_inv T := Subtype.ext (rowPermutation_read ha T)

end LeanSF.QtKostka
