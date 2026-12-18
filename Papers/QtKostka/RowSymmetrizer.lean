module

public import Papers.QtKostka.RowEmbedding

/-!
# The unnormalized row symmetrizer

The sum has coefficient one on each Hecke basis element from the
row subgroup. Its image under the regular orbit equivalence is exactly
the pullback of the sorted vector. The index of the basis element is
the inverse of the singleton reading word.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]

/-- A singleton word collapses to the sorted word exactly on the row subgroup. -/
theorem collapseWord_sorted_iff (hα : IsWeakComposition n α) (w : ContentWords n (onesContent n)) :
    collapseWord hα w = sortedContent hα ↔ BlockPerm α (singletonRows n w) := by
  have he : IsRefinement α (collapseWord hα w).val (standardize w.val) :=
    underlyingWord_refines hα _
  have hi : IsRefinement α (sortedContent hα).val (Equiv.refl _) :=
    underlyingWord_refines hα _
  constructor
  · intro h
    rw [h] at he
    exact (refinement_blockPerm hi he).symm
  · intro h
    have ht : IsRefinement α (sortedContent hα).val (standardize w.val) :=
      hi.blockPerm h.symm
    exact Subtype.ext (ht.underlying_eq hα)

/-- The regular orbit map reads the basis element at its singleton word. -/
theorem regularWords_basis (t : R) (w : ContentWords n (onesContent n)) :
    regularWords n t (regularBasis n t (singletonRows n w)) = wordBasis R n _ w := by
  rw [regularBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- Murphy's row element x, as a sum over the row subgroup of the given content. -/
noncomputable def rowSymmetrizer (n : ℕ) (α : Fin k → ℕ) (t : R) : Hecke n t :=
  ∑ σ : StandardWord n, if BlockPerm α σ then regularBasis n t σ else 0

/-- Its exact support and coefficients in the regular permutation module. -/
theorem rowSymmetrizer_coeff (t : R) (hα : IsWeakComposition n α)
    (w : ContentWords n (onesContent n)) :
    regularWords n t (rowSymmetrizer n α t) w =
      if collapseWord hα w = sortedContent hα then 1 else 0 := by
  rw [rowSymmetrizer, ← Equiv.sum_comp (singletonRows n), map_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simp only [collapseWord_sorted_iff]
    split_ifs
    · rw [regularWords_basis, wordBasis_apply, ite_eq_left rfl]
    rw [map_zero, Pi.zero_apply]
  · intro v _ hv
    split_ifs
    · rw [regularWords_basis, wordBasis_apply, ite_eq_right hv.symm]
    rw [map_zero, Pi.zero_apply]

/-- The row embedding takes the tensor generator to the actual row element. -/
theorem rowEmbedding_sorted (t : R) (hα : IsWeakComposition n α) :
    rowEmbedding t hα (sortedVector R hα) = rowSymmetrizer n α t := by
  apply (regularWords n t).injective
  change regularWords n t ((regularWords n t).symm (rowPullback R hα (sortedVector R hα))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext w
  rw [rowSymmetrizer_coeff t hα]
  exact wordBasis_apply R (sortedContent hα) _

end LeanSF.QtKostka
