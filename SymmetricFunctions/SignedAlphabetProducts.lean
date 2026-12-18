module

public import SymmetricFunctions.SignedAlphabet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! All signed letters regroup exactly into their positive/negative color pairs. -/

@[expose] public section

namespace LeanSF.SignedAlphabet

theorem prod_letters {α R : Type*} [Fintype α] [CommMonoid R] (f : Letter α → R) :
    letI := fintype α
    (∏ d, f d) = ∏ i, f (positive i) * f (negative i) := by
  let := fintype α
  calc
    _ = ∏ p : α × Bool, f (toLex p) := (toLex.prod_comp f).symm
    _ = _ := by simp only [Fintype.prod_prod_type, Fintype.prod_bool, positive, negative]

end LeanSF.SignedAlphabet
