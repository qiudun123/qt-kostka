module

public import Papers.QtKostka.RegularWords

/-!
# Algebra elements attached to the row vectors in (63)

The singleton words index a basis of the algebra via their row
permutations. The action on the singleton cyclic vector identifies
the algebra product itself for every choice of reduced row expression.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {R : Type*} [CommRing R] {w : Fin n → Fin k}
    {r s : List (Fin (n-1))}

/-- Index singleton words by their row permutations. -/
noncomputable def singletonRows (n : ℕ) : ContentWords n (onesContent n) ≃ StandardWord n :=
  (standardOnesEquiv n).symm.trans (Equiv.inv _)

/-- The indexing permutation is the same row reading as for any other content. -/
theorem singletonRows_apply (x : ContentWords n (onesContent n)) :
    singletonRows n x = rowPermutation x.val := rfl

/-- The basis of the presented algebra obtained from the singleton permutation module. -/
noncomputable def regularBasis (n : ℕ) (t : R) :
    Module.Basis (StandardWord n) R (Hecke n t) :=
  ((wordBasis R n (onesContent n)).map (regularWords n t).symm).reindex (singletonRows n)

/-- Given any content, the product attached to a row word equals the indicated algebra element. -/
theorem RowReduced.product (h : RowReduced w r) (t : R) :
    rowProduct n t r = regularBasis n t (rowPermutation w) := by
  let x := (singletonRows n).symm (rowPermutation w)
  have he : rowPermutation x.val = rowPermutation w :=
    (singletonRows n).apply_symm_apply (rowPermutation w)
  have hx : RowReduced x.val r := by
    rw [RowReduced, he]
    exact h
  rw [regularBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact (regularWords n t).eq_symm_apply.mpr (hx.action t)

/-- Independence of the representative before passing to tensors. -/
theorem RowReduced.product_eq (h : RowReduced w r) (h' : RowReduced w s) (t : R) :
    rowProduct n t r = rowProduct n t s := (h.product t).trans (h'.product t).symm

/-- The regular algebra is finite free, including at singular parameters. -/
theorem hecke_finite (n : ℕ) (t : R) : Module.Finite R (Hecke n t) :=
  Module.Finite.of_basis (regularBasis n t)

/-- Its rank over any nonzero commutative coefficient ring is n factorial. -/
theorem hecke_finrank [Nontrivial R] (n : ℕ) (t : R) :
    Module.finrank R (Hecke n t) = n.factorial := by
  rw [Module.finrank_eq_card_basis (regularBasis n t), Fintype.card_perm, Fintype.card_fin]

end LeanSF.QtKostka
