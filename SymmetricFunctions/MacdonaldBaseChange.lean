module

public import SymmetricFunctions.VertexBaseChange
public import SymmetricFunctions.OmegaBaseChange
public import SymmetricFunctions.CoordinateLaurentHom

/-! Actual Q(q,t) Macdonald modes and complete coordinates extended to a coefficient algebra. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra RationalFunction S]

noncomputable def macdonaldDOver (k : ℤ) : SymmetricFunction S →ₗ[S] SymmetricFunction S :=
  vertexOperator S (coefficientWeights RationalFunction S denominatorUnit) k

noncomputable def parameterCoordinatesOver (i : Fin 2) : SymmetricFunction S ≃ₐ[S] SymmetricFunction S :=
  (powerScaleEquiv S (coefficientWeights RationalFunction S (oneMinusParameterUnit i))).trans (omega S)

theorem coefficientBaseChange_macdonaldD (k : ℤ) (f : Symmetric) :
    coefficientBaseChange RationalFunction S (macdonaldD k f) =
      macdonaldDOver S k (coefficientBaseChange RationalFunction S f) :=
  coefficientBaseChange_vertexOperator RationalFunction S denominatorUnit k f

theorem coefficientBaseChange_parameterCoordinates (i : Fin 2) (f : Symmetric) :
    coefficientBaseChange RationalFunction S (parameterCompleteCoordinates i f) =
      parameterCoordinatesOver S i (coefficientBaseChange RationalFunction S f) := by
  change coefficientBaseChange RationalFunction S
    (omega RationalFunction (powerScaleEquiv RationalFunction (oneMinusParameterUnit i) f)) = _
  rw [coefficientBaseChange_omega, coefficientBaseChange_powerScaleEquiv]
  rfl

theorem coefficientBaseChange_parameterCoordinates_symm (i : Fin 2) (f : Symmetric) :
    coefficientBaseChange RationalFunction S ((parameterCompleteCoordinates i).symm f) =
      (parameterCoordinatesOver S i).symm (coefficientBaseChange RationalFunction S f) := by
  apply (parameterCoordinatesOver S i).injective
  rw [AlgEquiv.apply_symm_apply, ← coefficientBaseChange_parameterCoordinates,
    AlgEquiv.apply_symm_apply]

noncomputable def parameterCoordinateDOver (i : Fin 2) (k : ℤ) :
    SymmetricFunction S →ₗ[S] SymmetricFunction S :=
  (parameterCoordinatesOver S i).toLinearMap.comp
    ((macdonaldDOver S k).comp (parameterCoordinatesOver S i).symm.toLinearMap)

theorem coefficientBaseChange_parameterCoordinateD (i : Fin 2) (k : ℤ) (f : Symmetric) :
    coefficientBaseChange RationalFunction S (parameterCoordinateD i k f) =
      parameterCoordinateDOver S i k (coefficientBaseChange RationalFunction S f) := by
  change coefficientBaseChange RationalFunction S
    (parameterCompleteCoordinates i (macdonaldD k ((parameterCompleteCoordinates i).symm f))) = _
  rw [coefficientBaseChange_parameterCoordinates, coefficientBaseChange_macdonaldD,
    coefficientBaseChange_parameterCoordinates_symm]
  rfl

end LeanSF.CoefficientField
