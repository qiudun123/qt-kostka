module

public import SymmetricFunctions.DifferenceAlphabet

/-! Exact complete generating series of the virtual difference alphabet (1-b)X. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem map_negativeDegreeScale_completeSeries (R : Type*) [CommRing R] (b : R) :
    PowerSeries.map ((negativeAlphabet R).comp (degreeScale R b)).toRingHom (completeSeries R) =
      PowerSeries.rescale (MvPolynomial.C (-b)) (elementarySeries R) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale]
  simp only [completeSeries, elementarySeries, PowerSeries.coeff_mk]
  change negativeAlphabet R (degreeScale R b (complete R n)) =
    (MvPolynomial.C (-b)) ^ n * elementary R n
  rw [degreeScale_complete, map_smul, negativeAlphabet_complete, smul_smul]
  have hp : b ^ n * (-1 : R) ^ n = (-b) ^ n := by
    rw [← mul_pow, mul_neg, mul_one]
  rw [hp, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]

theorem map_differenceAlphabet_completeSeries (R : Type*) [CommRing R] [Algebra ℚ R] (b : R) :
    PowerSeries.map (differenceAlphabet R b).toRingHom (completeSeries R) =
      completeSeries R * PowerSeries.rescale (MvPolynomial.C (-b)) (elementarySeries R) := by
  rw [differenceAlphabet_eq_powerEvaluationSum, completeSeries_powerEvaluationSum,
    map_negativeDegreeScale_completeSeries]
  have hid : PowerSeries.map (AlgHom.id R (SymmetricFunction R)).toRingHom (completeSeries R) =
      completeSeries R := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map]
    rfl
  rw [hid]

end LeanSF.SymmetricFunction
