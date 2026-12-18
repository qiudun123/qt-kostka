module

public import SymmetricFunctions.GeometricSeriesUnit
public import SymmetricFunctions.CoefficientLinearExtension
public import Mathlib.RingTheory.LaurentSeries

/-! Coefficient extraction in an outer homogeneous power series with inner Laurent coefficients. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {A : Type*} [CommRing A]

noncomputable def laurentCoefficientSeries (k : ℤ) :
    PowerSeries (LaurentSeries A) →ₗ[A] PowerSeries A :=
  powerSeriesModuleMap (HahnSeries.coeff.linearMap (R := A) (V := A) k)

@[simp] theorem coeff_laurentCoefficientSeries (k : ℤ) (F : PowerSeries (LaurentSeries A)) (n : ℕ) :
    PowerSeries.coeff n (laurentCoefficientSeries k F) = (PowerSeries.coeff n F).coeff k := by
  rw [laurentCoefficientSeries, coeff_powerSeriesModuleMap]
  rfl

theorem outerGeometric_laurent_coefficient (S : LaurentSeries A) (u : A) (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n (PowerSeries.C S *
      (geometricUnit (HahnSeries.single (-1 : ℤ) u) : PowerSeries (LaurentSeries A)))).coeff k =
        u ^ n * S.coeff (k + n) := by
  rw [PowerSeries.coeff_C_mul, coeff_geometricUnit, HahnSeries.single_pow, HahnSeries.coeff_mul_single]
  have hi : k - n • (-1 : ℤ) = k + (n : ℤ) := by simp
  rw [hi, mul_comm]

theorem outerGeometric_constantTerm (F : PowerSeries A) (u : A) :
    laurentCoefficientSeries 0 (PowerSeries.C (F : LaurentSeries A) *
      (geometricUnit (HahnSeries.single (-1 : ℤ) u) : PowerSeries (LaurentSeries A))) =
        PowerSeries.rescale u F := by
  ext n
  rw [coeff_laurentCoefficientSeries, outerGeometric_laurent_coefficient, PowerSeries.coeff_rescale]
  simp only [zero_add, LaurentSeries.coeff_coe_powerSeries]

end LeanSF.FiniteKernel
