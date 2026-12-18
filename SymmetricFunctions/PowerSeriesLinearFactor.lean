module

public import Mathlib.RingTheory.PowerSeries.Basic

/-! A coefficient recurrence gives an exact equality after multiplying by linear power-series factors. -/

@[expose] public section

namespace LeanSF.PowerSeriesFactor

theorem linear_factor_mul_eq_of_recurrence {A : Type*} [CommRing A]
    (F G : PowerSeries A) (a b : A) (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G)
    (h : ∀ n, PowerSeries.coeff (n + 1) F - a * PowerSeries.coeff n F =
      PowerSeries.coeff (n + 1) G - b * PowerSeries.coeff n G) :
    (1 - PowerSeries.C a * PowerSeries.X) * F = (1 - PowerSeries.C b * PowerSeries.X) * G := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simpa only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero] using h0
  | succ n =>
    simpa only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] using h n

end LeanSF.PowerSeriesFactor
