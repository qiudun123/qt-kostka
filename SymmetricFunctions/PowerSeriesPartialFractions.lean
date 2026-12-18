module

public import SymmetricFunctions.GeometricPartialFractions
public import SymmetricFunctions.GeometricSeriesUnit

/-! Actual geometric power-series partial fractions transported to any commutative coefficient algebra. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K A ι : Type*} [Field K] [CommRing A]

noncomputable def geometricFactors (s : Finset ι) (v : ι → A) : PowerSeries A :=
  ∏ i ∈ s, (1 - PowerSeries.C (v i) * PowerSeries.X)

noncomputable def geometricProductInverse (s : Finset ι) (v : ι → A) : PowerSeries A :=
  ∏ i ∈ s, (geometricUnit (v i) : PowerSeries A)

noncomputable def geometricRatio (s : Finset ι) (v : ι → A) (b : A) : PowerSeries A :=
  geometricFactors s (fun j => b * v j) * geometricProductInverse s v

theorem rescale_constant (a c : A) : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

theorem rescale_geometricUnit (a v : A) :
    PowerSeries.rescale a (geometricUnit v : PowerSeries A) = (geometricUnit (a * v) : PowerSeries A) := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_geometricUnit, coeff_geometricUnit, mul_pow]

theorem rescale_geometricFactors (a : A) (s : Finset ι) (v : ι → A) :
    PowerSeries.rescale a (geometricFactors s v) = geometricFactors s (fun j => a * v j) := by
  simp only [geometricFactors, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_sub, map_one, map_mul, rescale_constant, PowerSeries.rescale_X, map_mul]
  ring

theorem rescale_geometricProductInverse (a : A) (s : Finset ι) (v : ι → A) :
    PowerSeries.rescale a (geometricProductInverse s v) = geometricProductInverse s (fun j => a * v j) := by
  simp only [geometricProductInverse, map_prod, rescale_geometricUnit]

theorem rescale_geometricRatio (a : A) (s : Finset ι) (v : ι → A) (b : A) :
    PowerSeries.rescale a (geometricRatio s v b) = geometricRatio s (fun j => a * v j) b := by
  rw [geometricRatio, map_mul, rescale_geometricFactors, rescale_geometricProductInverse, geometricRatio]
  congr 1
  congr 1
  funext j
  ring

theorem geometricFactors_mul_inverse (s : Finset ι) (v : ι → A) :
    geometricFactors s v * geometricProductInverse s v = 1 := by
  rw [geometricFactors, geometricProductInverse, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => geometric_factor_mul (v i))

theorem geometricFactors_erase_mul_inverse [DecidableEq ι]
    (s : Finset ι) (v : ι → A) (i : ι) (hi : i ∈ s) :
    geometricFactors (s.erase i) v * geometricProductInverse s v = (geometricUnit (v i) : PowerSeries A) := by
  have h : geometricProductInverse s v =
      (geometricUnit (v i) : PowerSeries A) * geometricProductInverse (s.erase i) v := by
    exact (Finset.mul_prod_erase s (fun j => (geometricUnit (v j) : PowerSeries A)) hi).symm
  rw [h]
  calc
    _ = (geometricUnit (v i) : PowerSeries A) *
      (geometricFactors (s.erase i) v * geometricProductInverse (s.erase i) v) := by ring
    _ = _ := by rw [geometricFactors_mul_inverse, mul_one]

theorem eval₂_geometricPolynomial (φ : K →+* A) (s : Finset ι) (u : ι → K) :
    (geometricPolynomial s u).eval₂ ((PowerSeries.C : A →+* PowerSeries A).comp φ) PowerSeries.X =
      geometricFactors s (fun j => φ (u j)) := by
  simp [geometricPolynomial, geometricFactors, Polynomial.eval₂_finsetProd]

theorem geometricSeries_cleared [DecidableEq ι] (φ : K →+* A) (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) :
    geometricFactors s (fun j => φ b * φ (u j)) =
      PowerSeries.C (φ b ^ s.card) * geometricFactors s (fun j => φ (u j)) +
        ∑ i ∈ s, PowerSeries.C (φ ((1 - b) * differenceWeight s u b i)) *
          geometricFactors (s.erase i) (fun j => φ (u j)) := by
  have h := congrArg (Polynomial.eval₂RingHom
    ((PowerSeries.C : A →+* PowerSeries A).comp φ) PowerSeries.X)
    (geometric_partial_fractions s u b hu h0)
  simpa [geometricPolynomial, geometricFactors, Polynomial.eval₂_finsetProd,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow] using h

theorem geometricSeries_partial_fractions [DecidableEq ι] (φ : K →+* A) (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) :
    geometricRatio s (fun j => φ (u j)) (φ b) = PowerSeries.C (φ b ^ s.card) +
      ∑ i ∈ s, PowerSeries.C (φ ((1 - b) * differenceWeight s u b i)) *
        (geometricUnit (φ (u i)) : PowerSeries A) := by
  rw [geometricRatio, geometricSeries_cleared φ s u b hu h0, add_mul, Finset.sum_mul,
    mul_assoc, geometricFactors_mul_inverse, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc, geometricFactors_erase_mul_inverse s _ i hi]

theorem geometricSeries_partial_fractions_rescale [DecidableEq ι] (φ : K →+* A)
    (s : Finset ι) (u : ι → K) (b : K) (a : A)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) :
    geometricRatio s (fun j => a * φ (u j)) (φ b) = PowerSeries.C (φ b ^ s.card) +
      ∑ i ∈ s, PowerSeries.C (φ ((1 - b) * differenceWeight s u b i)) *
        (geometricUnit (a * φ (u i)) : PowerSeries A) := by
  have h := congrArg (PowerSeries.rescale a) (geometricSeries_partial_fractions φ s u b hu h0)
  simpa only [map_add, map_sum, map_mul, rescale_constant, rescale_geometricUnit,
    rescale_geometricRatio] using h

end LeanSF.FiniteKernel
