module

public import SymmetricFunctions.ParameterCompleteCoordinates
public import SymmetricFunctions.ParameterCompleteAddition

/-! Actual conjugated M addition in complete coordinates has elementary coefficients depending only on the other parameter. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterCoordinateAddM (i : Fin 2) : Symmetric →ₐ[RationalFunction] Polynomial Symmetric :=
  (Polynomial.mapAlgHom (parameterCompleteCoordinates i).toAlgHom).comp
    (addMAlphabet.comp (parameterCompleteCoordinates i).symm.toAlgHom)

theorem parameterCoordinateAddM_elementary (i : Fin 2) (n : ℕ) :
    parameterCoordinateAddM i (elementary RationalFunction n) =
      Polynomial.mapAlgHom (parameterCompleteCoordinates i).toAlgHom (addMAlphabet (parameterComplete i n)) := by
  have he : (parameterCompleteCoordinates i).symm (elementary RationalFunction n) = parameterComplete i n := by
    apply (parameterCompleteCoordinates i).injective
    rw [AlgEquiv.apply_symm_apply, parameterCompleteCoordinates_parameterComplete]
  change Polynomial.mapAlgHom (parameterCompleteCoordinates i).toAlgHom
    (addMAlphabet ((parameterCompleteCoordinates i).symm (elementary RationalFunction n))) = _
  rw [he]

theorem coeff_parameterCoordinateAddM_elementary (i : Fin 2) (n r : ℕ) :
    (parameterCoordinateAddM i (elementary RationalFunction n)).coeff r =
      if r ≤ n then (if r = 0 then 1 else 1 - parameter i.rev) • elementary RationalFunction (n - r) else 0 := by
  rw [parameterCoordinateAddM_elementary, Polynomial.coeff_mapAlgHom_apply, coeff_addM_parameterComplete]
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr, ite_eq_left hr, map_smul, AlgEquiv.coe_toAlgHom,
      parameterCompleteCoordinates_parameterComplete]
  · rw [ite_eq_right hr, ite_eq_right hr, map_zero]

end LeanSF.CoefficientField
