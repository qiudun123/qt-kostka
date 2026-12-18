module

public import SymmetricFunctions.PowerSeriesPartialFractions
public import SymmetricFunctions.OuterLaurentExtraction

/-! Actual finite partial fractions at u*s/z and their full outer-series constant term. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K A ι : Type*} [Field K] [CommRing A] [DecidableEq ι]

theorem geometricRatio_atInverse (φ : K →+* A) (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) :
    geometricRatio s (fun j => HahnSeries.single (-1 : ℤ) (φ (u j))) (HahnSeries.C (φ b)) =
      PowerSeries.C (HahnSeries.C (φ (b ^ s.card))) +
        ∑ i ∈ s, PowerSeries.C (HahnSeries.C (φ ((1 - b) * differenceWeight s u b i))) *
          (geometricUnit (HahnSeries.single (-1 : ℤ) (φ (u i))) : PowerSeries (LaurentSeries A)) := by
  have h := geometricSeries_partial_fractions_rescale
    ((HahnSeries.C : A →+* LaurentSeries A).comp φ) s u b (HahnSeries.single (-1 : ℤ) (1 : A)) hu h0
  simpa only [RingHom.comp_apply, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero,
    one_mul, HahnSeries.single_pow, smul_zero, ← map_pow] using h

theorem geometricRatio_constantTerm (φ : K →+* A) (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0)
    (F : PowerSeries A) (hF : PowerSeries.coeff 0 F = 1) :
    laurentCoefficientSeries 0 (PowerSeries.C (F : LaurentSeries A) *
      geometricRatio s (fun j => HahnSeries.single (-1 : ℤ) (φ (u j))) (HahnSeries.C (φ b))) =
        PowerSeries.C (φ (b ^ s.card)) +
          ∑ i ∈ s, PowerSeries.C (φ ((1 - b) * differenceWeight s u b i)) * PowerSeries.rescale (φ (u i)) F := by
  rw [geometricRatio_atInverse φ s u b hu h0, mul_add, Finset.mul_sum, map_add, map_sum]
  congr 1
  · rw [mul_comm, laurentCoefficientSeries_constant_mul, laurentCoefficientSeries_C]
    rw [show (F : LaurentSeries A).coeff (0 : ℤ) = PowerSeries.coeff 0 F from
      LaurentSeries.coeff_coe_powerSeries F 0, hF, map_one, mul_one]
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, laurentCoefficientSeries_constant_mul, outerGeometric_constantTerm]

end LeanSF.FiniteKernel
