module

public import Papers.QtKostka.WordProducts

/-!
# The basis in (63) on the induced tensor product itself

Every basis element is the product prescribed by the manuscript
tensored with one. The action rule is transported back to the
quotient, whose left action was defined by multiplication.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]
    {w : ContentWords n α} {r : List (Fin (n-1))}

/-- The basis indexed by row-standard words of the given content. -/
noncomputable def inducedBasis (hα : IsWeakComposition n α) (t : R) :
    Module.Basis (ContentWords n α) R (InducedModule n α t) :=
  (wordBasis R n α).map (inducedWords hα t).symm

/-- The transported basis vector has exactly the desired word as its image. -/
theorem inducedWords_basis (hα : IsWeakComposition n α) (t : R) (w : ContentWords n α) :
    inducedWords hα t (inducedBasis hα t w) = wordBasis R n α w := by
  rw [inducedBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- In the actual induced module the basis vector is T_{w_a} tensor one. -/
theorem inducedBasis_eq_tensor (hα : IsWeakComposition n α) (t : R) (hr : RowReduced w.val r) :
    inducedBasis hα t w = inducedTensor α n t (rowProduct n t r) 1 := by
  rw [inducedBasis, Module.Basis.map_apply, hr.tensor]

/-- The initial word represents the tensor generator. -/
theorem inducedBasis_sorted (hα : IsWeakComposition n α) (t : R) :
    inducedBasis hα t (sortedContent hα) = inducedUnit n α t := by
  apply (inducedWords hα t).injective
  rw [inducedWords_basis, inducedWords_unit, sortedVector]

/-- Equation (63) for the left multiplication action in the prescribed tensor basis. -/
theorem inducedAction_basis (hα : IsWeakComposition n α) (t : R) (i : Fin (n-1))
    (w : ContentWords n α) :
    inducedAction n α t (generator n t i) (inducedBasis hα t w) =
      if w.val (smallLetter i) < w.val (largeLetter i) then inducedBasis hα t (wordStep i w)
      else if w.val (smallLetter i) = w.val (largeLetter i) then t • inducedBasis hα t w
      else (t-1) • inducedBasis hα t w + t • inducedBasis hα t (wordStep i w) := by
  apply (inducedWords hα t).injective
  rw [inducedWords_action, inducedWords_basis, wordAction_basis]
  split_ifs <;> simp only [map_smul, map_add, inducedWords_basis]

end LeanSF.QtKostka
