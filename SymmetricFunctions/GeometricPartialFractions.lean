module

public import SymmetricFunctions.NodalReflection
public import SymmetricFunctions.FiniteKernelPartialFractions
public import SymmetricFunctions.DifferenceWeightSum

/-! The actual nodal partial fractions reflected into cleared geometric factors. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K ι : Type*} [Field K] [DecidableEq ι]

theorem geometric_partial_fractions_shift (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) :
    geometricPolynomial s (fun j => b * u j) = geometricPolynomial s u +
      ∑ i ∈ s, Polynomial.C ((1 - b) * u i * differenceWeight s u b i) * Polynomial.X *
        geometricPolynomial (s.erase i) u := by
  have h := congrArg (Polynomial.reflect s.card) (nodal_difference_partial_fractions s u b hu)
  simp only [Polynomial.reflect_add, reflect_finset_sum, reflect_nodal] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.reflect_C_mul, reflect_nodal_erase s u i hi]
  ac_rfl

theorem geometric_partial_fractions (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) :
    geometricPolynomial s (fun j => b * u j) =
      Polynomial.C (b ^ s.card) * geometricPolynomial s u +
        ∑ i ∈ s, Polynomial.C ((1 - b) * differenceWeight s u b i) *
          geometricPolynomial (s.erase i) u := by
  have ht (i : ι) (hi : i ∈ s) :
      Polynomial.C ((1 - b) * u i * differenceWeight s u b i) * Polynomial.X *
          geometricPolynomial (s.erase i) u =
        Polynomial.C ((1 - b) * differenceWeight s u b i) * geometricPolynomial (s.erase i) u -
          Polynomial.C ((1 - b) * differenceWeight s u b i) * geometricPolynomial s u := by
    have hp : geometricPolynomial s u =
        (1 - Polynomial.C (u i) * Polynomial.X) * geometricPolynomial (s.erase i) u := by
      exact (Finset.mul_prod_erase s (fun j => 1 - Polynomial.C (u j) * Polynomial.X) hi).symm
    rw [hp]
    simp only [map_mul]
    ring
  rw [geometric_partial_fractions_shift s u b hu, Finset.sum_congr rfl ht,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum,
    differenceWeight_sum s u b hu h0]
  rw [map_sub, map_one]
  ring

end LeanSF.FiniteKernel
