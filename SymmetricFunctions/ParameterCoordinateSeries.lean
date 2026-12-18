module

public import SymmetricFunctions.ParameterCompleteCoordinates
public import SymmetricFunctions.DifferenceAlphabetSeries
public import SymmetricFunctions.VertexLaurent
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! The actual coordinate-transformed vertex exterior series satisfies a cleared generating ratio identity. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem map_parameterCompleteCoordinates_vertexExterior (i : Fin 2) :
    PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom (vertexExteriorSeries RationalFunction) =
      PowerSeries.rescale (-1) (PowerSeries.map (oneMinusParameter i).toAlgHom.toRingHom
        (completeSeries RationalFunction)) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  simp only [vertexExteriorSeries, completeSeries, PowerSeries.coeff_mk]
  change parameterCompleteCoordinates i ((-1 : RationalFunction) ^ n • elementary RationalFunction n) =
    (-1 : Symmetric) ^ n * oneMinusParameter i (complete RationalFunction n)
  rw [map_smul, parameterCompleteCoordinates_elementary]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]

theorem map_parameterCompleteCoordinates_vertexExterior_mul_elementary (i : Fin 2) :
    PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom (vertexExteriorSeries RationalFunction) *
      elementarySeries RationalFunction =
      PowerSeries.rescale (MvPolynomial.C (parameter i)) (elementarySeries RationalFunction) := by
  have hs : PowerSeries.map (oneMinusParameter i).toAlgHom.toRingHom (completeSeries RationalFunction) =
      completeSeries RationalFunction * PowerSeries.rescale (MvPolynomial.C (-parameter i))
        (elementarySeries RationalFunction) := by
    rw [oneMinusParameter_eq_differenceAlphabet]
    exact map_differenceAlphabet_completeSeries RationalFunction (parameter i)
  have hc : (MvPolynomial.C (-parameter i) : Symmetric) * (-1) = MvPolynomial.C (parameter i) := by
    rw [map_neg]
    ring
  rw [map_parameterCompleteCoordinates_vertexExterior, hs, map_mul,
    PowerSeries.rescale_rescale, hc]
  rw [mul_right_comm _ _ (elementarySeries RationalFunction), completeSeries_elementarySeries, one_mul]

theorem parameterCoordinateExterior_coeff (i : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom
      (vertexExteriorSeries RationalFunction)) =
      parameterCompleteCoordinates i (signedElementaryInt RationalFunction n) := by
  rw [PowerSeries.coeff_map]
  simp only [vertexExteriorSeries, PowerSeries.coeff_mk, signedElementaryInt_natCast]
  rfl

theorem parameterCoordinateExterior_convolution (i : Fin 2) (n : ℕ) :
    (∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, parameterCompleteCoordinates i
      (signedElementaryInt RationalFunction a.1) * elementary RationalFunction a.2) =
      parameter i ^ n • elementary RationalFunction n := by
  have h := congrArg (PowerSeries.coeff n)
    (map_parameterCompleteCoordinates_vertexExterior_mul_elementary i)
  simp only [PowerSeries.coeff_mul, parameterCoordinateExterior_coeff, PowerSeries.coeff_rescale,
    elementarySeries, PowerSeries.coeff_mk] at h
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow] using h

theorem parameterCoordinateExterior_recurrence (i : Fin 2) (n : ℕ) :
    parameterCompleteCoordinates i (signedElementaryInt RationalFunction (n + 1 : ℕ)) =
      (parameter i ^ (n + 1) - 1) • elementary RationalFunction (n + 1) -
        ∑ r ∈ Finset.range n, parameterCompleteCoordinates i
          (signedElementaryInt RationalFunction (r + 1 : ℕ)) * elementary RationalFunction (n - r) := by
  have h := parameterCoordinateExterior_convolution i (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at h
  simp only [Nat.sub_self, elementary_zero, mul_one] at h
  rw [Finset.sum_range_succ'] at h
  have hv0 : parameterCompleteCoordinates i (signedElementaryInt RationalFunction 0) = 1 := by
    change parameterCompleteCoordinates i (signedElementaryInt RationalFunction ((0 : ℕ) : ℤ)) = 1
    rw [signedElementaryInt_natCast, pow_zero, one_smul, elementary_zero, map_one]
  simp only [Nat.cast_zero, hv0, one_mul, Nat.sub_zero, Nat.add_sub_add_right] at h
  apply eq_sub_iff_add_eq.mpr
  rw [sub_smul, one_smul]
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = (∑ r ∈ Finset.range n, parameterCompleteCoordinates i
      (signedElementaryInt RationalFunction (r + 1 : ℕ)) * elementary RationalFunction (n - r)) +
        elementary RationalFunction (n + 1) +
          parameterCompleteCoordinates i (signedElementaryInt RationalFunction (n + 1 : ℕ)) := by abel
    _ = _ := h

end LeanSF.CoefficientField
