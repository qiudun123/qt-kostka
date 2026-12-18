module

public import SymmetricFunctions.OuterLaurentGeometric

/-! Actual inner Laurent extraction is linear over outer power series whose coefficients are inner constants. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {A : Type*} [CommRing A]

theorem laurentCoefficientSeries_map_mul (k : ℤ) (G : PowerSeries A) (H : PowerSeries (LaurentSeries A)) :
    laurentCoefficientSeries k (PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A) G * H) =
      G * laurentCoefficientSeries k H := by
  apply PowerSeries.ext
  intro n
  rw [coeff_laurentCoefficientSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
    coeff_laurentCoefficientSeries]

theorem laurentCoefficientSeries_constant_mul (k : ℤ) (c : A) (H : PowerSeries (LaurentSeries A)) :
    laurentCoefficientSeries k (PowerSeries.C (HahnSeries.C c) * H) =
      PowerSeries.C c * laurentCoefficientSeries k H := by
  have h := laurentCoefficientSeries_map_mul k (PowerSeries.C c) H
  rw [PowerSeries.map_C] at h
  exact h

theorem laurentCoefficientSeries_C (k : ℤ) (S : LaurentSeries A) :
    laurentCoefficientSeries k (PowerSeries.C S) = PowerSeries.C (S.coeff k) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_laurentCoefficientSeries]
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

end LeanSF.FiniteKernel
