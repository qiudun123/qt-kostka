module

public import SymmetricFunctions.InversePolynomialHom
public import SymmetricFunctions.ParameterCoordinateVertex

/-! Actual coordinate M-addition at the inverse Laurent variable and conjugated integer modes. -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def parameterCoordinateLaurent (i : Fin 2) : Symmetric →ₐ[RationalFunction] LaurentSeries Symmetric :=
  (polynomialAtInverseAlgHomOver RationalFunction Symmetric).comp (parameterCoordinateAddM i)

@[simp] theorem parameterCoordinateLaurent_apply (i : Fin 2) (f : Symmetric) :
    parameterCoordinateLaurent i f = polynomialAtInverse (parameterCoordinateAddM i f) := by
  change polynomialAtInverseAlgHomOver RationalFunction Symmetric (parameterCoordinateAddM i f) = _
  exact polynomialAtInverseAlgHomOver_apply _ _ _

noncomputable def parameterCoordinateD (i : Fin 2) (k : ℤ) : Symmetric →ₗ[RationalFunction] Symmetric :=
  (parameterCompleteCoordinates i).toLinearMap.comp
    ((macdonaldD k).comp (parameterCompleteCoordinates i).symm.toLinearMap)

theorem parameterCoordinateD_laurent (i : Fin 2) (k : ℤ) (f : Symmetric) :
    parameterCoordinateD i k f =
      (parameterCoordinateLaurent i f *
        ((PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom
          (SymmetricFunction.vertexExteriorSeries RationalFunction)) : LaurentSeries Symmetric)).coeff k := by
  have h := parameterCoordinateVertex_laurent i k ((parameterCompleteCoordinates i).symm f)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [parameterCoordinateLaurent_apply]
  exact h

end LeanSF.CoefficientField
