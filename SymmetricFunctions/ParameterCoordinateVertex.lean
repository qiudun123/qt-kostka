module

public import SymmetricFunctions.ParameterCoordinateAddition
public import SymmetricFunctions.ParameterCoordinateSeries
public import SymmetricFunctions.CoefficientContractNaturality
public import SymmetricFunctions.D0Operator

/-! Exact conjugated Laurent semantics for every actual integer D mode in divided-complete coordinates. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem parameterCoordinateAddM_coordinates (i : Fin 2) (f : Symmetric) :
    parameterCoordinateAddM i (parameterCompleteCoordinates i f) =
      Polynomial.mapAlgHom (parameterCompleteCoordinates i).toAlgHom (addMAlphabet f) := by
  change Polynomial.mapAlgHom (parameterCompleteCoordinates i).toAlgHom
    (addMAlphabet ((parameterCompleteCoordinates i).symm (parameterCompleteCoordinates i f))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem parameterCoordinateVertex_coefficient (i : Fin 2) (k : ℤ) :
    ((PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom
      (vertexExteriorSeries RationalFunction) : LaurentSeries Symmetric)).coeff k =
      parameterCompleteCoordinates i (signedElementaryInt RationalFunction k) := by
  by_cases hk : 0 ≤ k
  · have hc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    conv_lhs => rw [← hc]
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
    simp only [vertexExteriorSeries, PowerSeries.coeff_mk]
    change parameterCompleteCoordinates i ((-1 : RationalFunction) ^ k.toNat • elementary RationalFunction k.toNat) = _
    rw [signedElementaryInt, ite_eq_left hk]
  · rw [PowerSeries.coeff_coe, ite_eq_left (not_le.mp hk),
      signedElementaryInt_of_neg RationalFunction (not_le.mp hk), map_zero]

theorem parameterCoordinateVertex_contract (i : Fin 2) (k : ℤ) (f : Symmetric) :
    parameterCompleteCoordinates i (macdonaldD k f) =
      polynomialCoefficientContract RationalFunction Symmetric
        (fun r => parameterCompleteCoordinates i (signedElementaryInt RationalFunction (k + r)))
        (parameterCoordinateAddM i (parameterCompleteCoordinates i f)) := by
  change (parameterCompleteCoordinates i).toAlgHom
    (polynomialCoefficientContract RationalFunction Symmetric
      (fun r => signedElementaryInt RationalFunction (k + r)) (addMAlphabet f)) = _
  rw [polynomialCoefficientContract_map, parameterCoordinateAddM_coordinates]
  simp only [AlgEquiv.coe_toAlgHom]

theorem parameterCoordinateVertex_laurent (i : Fin 2) (k : ℤ) (f : Symmetric) :
    parameterCompleteCoordinates i (macdonaldD k f) =
      (polynomialAtInverse (parameterCoordinateAddM i (parameterCompleteCoordinates i f)) *
        ((PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom
          (vertexExteriorSeries RationalFunction)) : LaurentSeries Symmetric)).coeff k := by
  rw [coeff_polynomialAtInverse_mul]
  simp only [parameterCoordinateVertex_coefficient]
  exact parameterCoordinateVertex_contract i k f

end LeanSF.CoefficientField
