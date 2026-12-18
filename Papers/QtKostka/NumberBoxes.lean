module

public import Papers.QtKostka.Cocharge

/-!
# Standard tableaux and weakly increasing labels

Replacing each label by the corresponding entry of the sequence
inverts numbering all boxes, including when several consecutive
entries agree.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- All semistandard fillings on the indicated alphabet, without fixing the content. -/
abbrev AllSSYT (lam : Nat.Partition n) (k : ℕ) :=
  {w : Fin n → Fin k // SemistandardWord lam w}

/-- The weak sequences with the indicated strict comparisons. -/
abbrev CutSequence (n k : ℕ) (A : Finset (Fin (n-1))) :=
  {v : Fin n → Fin k // IsOrdinary A v}

/-- Replace the labels of a standard tableau by the entries of a sequence. -/
theorem standardize_recover (x : SYT lam) (v : CutSequence n k (tableauDes x)) :
    standardize (v.val ∘ x.val) = x.val := by
  rw [standardize_eq_tableau_iff]
  have he : v.val ∘ x.val ∘ x.val.symm = v.val :=
    funext fun i => congrArg v.val (x.val.apply_symm_apply i)
  rw [Function.comp_assoc, he]
  exact v.property

/-- The replacement gives weak rows and strict columns. -/
noncomputable def fillTableau (x : SYT lam) (v : CutSequence n k (tableauDes x)) :
    AllSSYT lam k :=
  ⟨v.val ∘ x.val, (standardize_tableau_iff lam _).mp
    (by rw [standardize_recover x v]; exact x.property)⟩

/-- A change of the indexing tableau preserves a sequence with the same entries. -/
theorem cutSequence_heq {x y : SYT lam} (h : x = y)
    {u : CutSequence n k (tableauDes x)} {v : CutSequence n k (tableauDes y)}
    (he : u.val = v.val) : HEq u v := by
  subst y
  exact heq_of_eq (Subtype.ext he)

/-- Reading the sequence in label order and standardizing constitute the inverse. -/
noncomputable def numberBoxes (lam : Nat.Partition n) (k : ℕ) :
    AllSSYT lam k ≃ (Σ x : SYT lam, CutSequence n k (tableauDes x)) where
  toFun w :=
    let x : SYT lam := ⟨standardize w.val, (standardize_tableau_iff lam _).mpr w.property⟩
    ⟨x, ⟨w.val ∘ x.val.symm, (standardize_eq_tableau_iff _ x).mp rfl⟩⟩
  invFun xv := fillTableau xv.1 xv.2
  left_inv w := Subtype.ext (funext fun a => congrArg w.val ((standardize w.val).symm_apply_apply a))
  right_inv := by
    rintro ⟨x,v⟩
    have he : (⟨standardize (fillTableau x v).val, (standardize_tableau_iff _ _).mpr
      (fillTableau x v).property⟩ : SYT lam) = x := Subtype.ext (standardize_recover x v)
    apply Sigma.ext he
    apply cutSequence_heq he
    change (v.val ∘ x.val) ∘ (standardize (v.val ∘ x.val)).symm = v.val
    rw [standardize_recover x v]
    exact funext fun a => congrArg v.val (x.val.apply_symm_apply a)

/-- Label reindexing does not change the sum of the entries. -/
theorem fillTableau_sum (x : SYT lam) (v : CutSequence n k (tableauDes x)) :
    (∑ a, ((fillTableau x v).val a).val) = ∑ i, (v.val i).val :=
  Equiv.sum_comp x.val (fun i => (v.val i).val)

end LeanSF.QtKostka
