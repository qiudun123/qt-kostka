module

public import SymmetricFunctions.ParameterCoordinateAddition

/-! The actual coordinate M-addition satisfies a cleared generating factor on elementary generators. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem parameterCoordinateAddM_elementary_recurrence (i : Fin 2) (n : ℕ) :
    parameterCoordinateAddM i (elementary RationalFunction (n + 1)) -
        Polynomial.X * parameterCoordinateAddM i (elementary RationalFunction n) =
      Polynomial.C (elementary RationalFunction (n + 1)) -
        parameter i.rev • (Polynomial.X * Polynomial.C (elementary RationalFunction n)) := by
  apply Polynomial.ext
  intro r
  cases r with
  | zero =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
      coeff_parameterCoordinateAddM_elementary, Polynomial.coeff_smul, Polynomial.coeff_C,
      Nat.zero_le, ite_true, Nat.sub_zero, one_smul, smul_zero, sub_zero]
  | succ r =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_smul]
    rw [coeff_parameterCoordinateAddM_elementary, coeff_parameterCoordinateAddM_elementary]
    cases r with
    | zero =>
      simp only [Nat.zero_le, Nat.succ_le_succ_iff, ite_true, Nat.sub_zero,
        Nat.add_sub_cancel, one_smul, Nat.succ_ne_zero, ite_false, Polynomial.coeff_C]
      rw [sub_smul, one_smul]
      abel
    | succ r =>
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, smul_zero, sub_zero]
      by_cases hr : r + 1 ≤ n
      · have hr' : r + 1 + 1 ≤ n + 1 := by omega
        rw [ite_eq_left hr', ite_eq_left hr]
        simp only [Nat.add_sub_add_right, sub_self]
      · have hr' : ¬ r + 1 + 1 ≤ n + 1 := by omega
        rw [ite_eq_right hr', ite_eq_right hr, sub_self]

theorem parameterCoordinateAddM_elementarySeries_factor (i : Fin 2) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial Symmetric) * PowerSeries.X) *
        PowerSeries.map (parameterCoordinateAddM i).toRingHom (elementarySeries RationalFunction) =
      (1 - PowerSeries.C (parameter i.rev • (Polynomial.X : Polynomial Symmetric)) * PowerSeries.X) *
        PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (elementarySeries RationalFunction) := by
  refine PowerSeriesFactor.linear_factor_mul_eq_of_recurrence
    (A := Polynomial Symmetric)
    (PowerSeries.map (parameterCoordinateAddM i).toRingHom (elementarySeries RationalFunction))
    (PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (elementarySeries RationalFunction))
    (Polynomial.X : Polynomial Symmetric) (parameter i.rev • (Polynomial.X : Polynomial Symmetric)) ?_ ?_
  · simp [elementarySeries]
  · intro n
    simp only [PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk]
    change parameterCoordinateAddM i (elementary RationalFunction (n + 1)) -
      Polynomial.X * parameterCoordinateAddM i (elementary RationalFunction n) = _
    simpa only [smul_mul_assoc] using parameterCoordinateAddM_elementary_recurrence i n

end LeanSF.CoefficientField
