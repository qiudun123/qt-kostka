module

public import SymmetricFunctions.ParameterComplete
public import SymmetricFunctions.AddMAlphabet
public import SymmetricFunctions.PowerSeriesLinearFactor

/-! Actual M-alphabet addition on divided completes and its cleared two-variable generating factor. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem coeff_addM_parameterComplete (i : Fin 2) (n r : ℕ) :
    (addMAlphabet (parameterComplete i n)).coeff r =
      if r ≤ n then (if r = 0 then 1 else 1 - parameter i.rev) • parameterComplete i (n - r) else 0 := by
  rw [coeff_addMAlphabet, starPerp_elementary_parameterComplete]

theorem addM_parameterComplete_recurrence (i : Fin 2) (n : ℕ) :
    addMAlphabet (parameterComplete i (n + 1)) - Polynomial.X * addMAlphabet (parameterComplete i n) =
      Polynomial.C (parameterComplete i (n + 1)) -
        parameter i.rev • (Polynomial.X * Polynomial.C (parameterComplete i n)) := by
  apply Polynomial.ext
  intro r
  cases r with
  | zero => simp [coeff_addM_parameterComplete]
  | succ r =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_smul]
    rw [coeff_addM_parameterComplete, coeff_addM_parameterComplete]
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

noncomputable def parameterCompleteSeries (i : Fin 2) : PowerSeries Symmetric :=
  PowerSeries.mk (parameterComplete i)

theorem addM_parameterCompleteSeries_factor (i : Fin 2) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial Symmetric) * PowerSeries.X) *
        PowerSeries.map addMAlphabet.toRingHom (parameterCompleteSeries i) =
      (1 - PowerSeries.C (parameter i.rev • (Polynomial.X : Polynomial Symmetric)) * PowerSeries.X) *
        PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (parameterCompleteSeries i) := by
  refine PowerSeriesFactor.linear_factor_mul_eq_of_recurrence
    (A := Polynomial Symmetric)
    (PowerSeries.map addMAlphabet.toRingHom (parameterCompleteSeries i))
    (PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (parameterCompleteSeries i))
    (Polynomial.X : Polynomial Symmetric) (parameter i.rev • (Polynomial.X : Polynomial Symmetric)) ?_ ?_
  · simp only [PowerSeries.coeff_map, parameterCompleteSeries, PowerSeries.coeff_mk,
      parameterComplete_zero, map_one]
  · intro n
    simp only [PowerSeries.coeff_map, parameterCompleteSeries, PowerSeries.coeff_mk]
    change addMAlphabet (parameterComplete i (n + 1)) - Polynomial.X * addMAlphabet (parameterComplete i n) =
      Polynomial.C (parameterComplete i (n + 1)) -
        (parameter i.rev • Polynomial.X) * Polynomial.C (parameterComplete i n)
    simpa only [smul_mul_assoc] using addM_parameterComplete_recurrence i n

end LeanSF.CoefficientField
