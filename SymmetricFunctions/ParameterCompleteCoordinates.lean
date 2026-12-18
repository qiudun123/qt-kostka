module

public import SymmetricFunctions.ParameterCompleteBasis
public import SymmetricFunctions.CompleteBasisCoefficients

/-! Actual algebra coordinates in which divided complete functions are the elementary generators. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterCompleteCoordinates (i : Fin 2) : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  (oneMinusParameter i).trans (omega RationalFunction)

theorem parameterCompleteCoordinates_apply (i : Fin 2) (f : Symmetric) :
    parameterCompleteCoordinates i f = omega RationalFunction (oneMinusParameter i f) := rfl

@[simp] theorem parameterCompleteCoordinates_parameterComplete (i : Fin 2) (n : ℕ) :
    parameterCompleteCoordinates i (parameterComplete i n) = elementary RationalFunction n := by
  change omega RationalFunction (oneMinusParameter i ((oneMinusParameter i).symm (complete RationalFunction n))) = _
  rw [AlgEquiv.apply_symm_apply, omega_complete]

theorem parameterCompleteCoordinates_product (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    parameterCompleteCoordinates i (parameterCompleteProduct i μ) =
      MvPolynomial.monomial (partitionExponent μ) 1 := by
  change omega RationalFunction (oneMinusParameter i ((oneMinusParameter i).symm (completeProduct RationalFunction μ))) = _
  rw [AlgEquiv.apply_symm_apply, omega_completeProduct, elementaryProduct_eq_monomial]

theorem parameterCompleteCoordinates_elementary (i : Fin 2) (n : ℕ) :
    parameterCompleteCoordinates i (elementary RationalFunction n) = oneMinusParameter i (complete RationalFunction n) := by
  rw [parameterCompleteCoordinates_apply]
  change omega RationalFunction (powerScaleEquiv RationalFunction (oneMinusParameterUnit i) (elementary RationalFunction n)) = _
  rw [omega_powerScaleEquiv, omega_elementary]
  rfl

theorem parameterCompleteCoordinates_isHomogeneous (i : Fin 2) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (parameterCompleteCoordinates i f) n :=
  omega_isHomogeneous RationalFunction (oneMinusParameter_isHomogeneous i hf)

theorem parameterCompleteBasis_repr_eq_coeff (i : Fin 2) (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n) :
    (parameterCompleteBasis i n).repr f μ =
      (parameterCompleteCoordinates i f.val).coeff (partitionExponent μ) := by
  rw [parameterCompleteBasis_repr, completeBasis_repr_eq_coeff, homogeneousPowerScaleEquiv_coe]
  rfl

end LeanSF.CoefficientField
