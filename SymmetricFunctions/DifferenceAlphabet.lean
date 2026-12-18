module

public import SymmetricFunctions.DegreeScale
public import SymmetricFunctions.CompleteAddition
public import SymmetricFunctions.NegativeAlphabet
public import SymmetricFunctions.OneAlphabetFunctions

/-! The actual virtual difference alphabet (1-b)X and its single-letter complete values. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def differenceAlphabet (R : Type*) [CommRing R] [Algebra ℚ R] (b : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R := powerScale R (fun j => 1 - b ^ (j : ℕ))

@[simp] theorem differenceAlphabet_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (b : R) (j : ℕ+) :
    differenceAlphabet R b (powerSum R j) = (1 - b ^ (j : ℕ)) • powerSum R j :=
  powerScale_powerSum R _ j

theorem differenceAlphabet_eq_powerEvaluationSum (R : Type*) [CommRing R] [Algebra ℚ R] (b : R) :
    differenceAlphabet R b = powerEvaluationSum R (SymmetricFunction R) (AlgHom.id R _)
      ((negativeAlphabet R).comp (degreeScale R b)) := by
  apply power_algHom_ext
  intro j
  simp only [differenceAlphabet_powerSum, powerEvaluationSum_powerSum, AlgHom.id_apply,
    AlgHom.comp_apply, degreeScale_powerSum, map_smul, negativeAlphabet_powerSum,
    neg_smul, smul_neg, sub_eq_add_neg, add_smul, one_smul]

theorem oneAlphabet_negativeDegreeScale_completeSeries (R : Type*) [CommRing R] (b : R) :
    PowerSeries.map ((oneAlphabet R).comp ((negativeAlphabet R).comp (degreeScale R b))).toRingHom
      (completeSeries R) = 1 - PowerSeries.C b * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  simp only [completeSeries, PowerSeries.coeff_mk]
  change oneAlphabet R (negativeAlphabet R (degreeScale R b (complete R n))) =
    PowerSeries.coeff n (1 - PowerSeries.C b * PowerSeries.X)
  simp only [degreeScale_complete, map_smul, negativeAlphabet_complete]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => rw [oneAlphabet_elementary_one]; simp
    | succ n => rw [oneAlphabet_elementary_eq_zero R (n + 1 + 1) (by omega)]; simp

theorem oneAlphabet_difference_completeSeries (R : Type*) [CommRing R] [Algebra ℚ R] (b : R) :
    PowerSeries.map ((oneAlphabet R).comp (differenceAlphabet R b)).toRingHom (completeSeries R) =
      (1 - PowerSeries.C b * PowerSeries.X) * PowerSeries.map (oneAlphabet R).toRingHom (completeSeries R) := by
  have he : (oneAlphabet R).comp (differenceAlphabet R b) = powerEvaluationSum R R (oneAlphabet R)
      ((oneAlphabet R).comp ((negativeAlphabet R).comp (degreeScale R b))) := by
    apply power_algHom_ext
    intro j
    simp only [AlgHom.comp_apply, differenceAlphabet_powerSum, powerEvaluationSum_powerSum,
      degreeScale_powerSum, map_smul, negativeAlphabet_powerSum, neg_smul, map_neg]
    have hone : oneAlphabet R (powerSum R j) = 1 := oneAlphabet_powerSumAux R j j.property
    rw [hone]
    simp only [smul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]
  rw [he, completeSeries_powerEvaluationSum, oneAlphabet_negativeDegreeScale_completeSeries, mul_comm]

theorem oneAlphabet_difference_complete_succ (R : Type*) [CommRing R] [Algebra ℚ R] (b : R) (n : ℕ) :
    oneAlphabet R (differenceAlphabet R b (complete R (n + 1))) = 1 - b := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (oneAlphabet_difference_completeSeries R b)
  rw [PowerSeries.coeff_map] at h
  simp only [completeSeries, PowerSeries.coeff_mk] at h
  change oneAlphabet R (differenceAlphabet R b (complete R (n + 1))) =
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C b * PowerSeries.X) *
      PowerSeries.map (oneAlphabet R).toRingHom (completeSeries R)) at h
  have hc (r : ℕ) : PowerSeries.coeff r
      (PowerSeries.map (oneAlphabet R).toRingHom (completeSeries R)) = 1 := by
    rw [PowerSeries.coeff_map]
    simp only [completeSeries, PowerSeries.coeff_mk]
    change oneAlphabet R (complete R r) = 1
    exact oneAlphabet_complete R r
  simpa only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, hc, mul_one] using h

end LeanSF.SymmetricFunction
