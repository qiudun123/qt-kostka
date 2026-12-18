module

public import SymmetricFunctions.SignedAlphabet
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The manuscript's signed letter weight: rho times x for a positive letter, minus x for a negative letter. -/

@[expose] public section

namespace LeanSF.SignedAlphabet

variable {α R : Type*} [CommRing R]

noncomputable def weight (rho : R) (c : Letter α) : MvPolynomial α R :=
  if (ofLex c).2 then MvPolynomial.C rho * MvPolynomial.X (value c) else -MvPolynomial.X (value c)

@[simp] theorem weight_negative (rho : R) (a : α) : weight rho (negative a) = -MvPolynomial.X a := rfl

@[simp] theorem weight_positive (rho : R) (a : α) :
    weight rho (positive a) = MvPolynomial.C rho * MvPolynomial.X a := rfl

theorem weight_isHomogeneous (rho : R) (c : Letter α) : (weight rho c).IsHomogeneous 1 := by
  unfold weight
  split_ifs
  · exact (MvPolynomial.isHomogeneous_X R (value c)).C_mul rho
  · exact (MvPolynomial.isHomogeneous_X R (value c)).neg

end LeanSF.SignedAlphabet
