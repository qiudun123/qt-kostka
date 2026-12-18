module

public import SymmetricFunctions.MacdonaldD0ConjugateSpectrum
public import SymmetricFunctions.D0MonicEigenbasis
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Conjugate dominance support in the second actual divided-complete basis for every original D0 eigenvector, including the unique monic basis. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction
open scoped Matrix

theorem D0_eigenvector_tParameterComplete_support (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val)
    (ν : Nat.Partition n) (hν : (parameterCompleteBasis 1 n).repr f ν ≠ 0) :
    partitionDominanceLE μ.conjugate ν := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction := macdonaldDParameterMatrix 1 0 n
    have hA : ∀ i j, A i j ≠ 0 → j ≤ i := fun i j hij =>
      macdonaldDParameterMatrix_dominance 1 n i j hij
    have he := D0_parameterComplete_coordinates_eigenvalue_at 1 n μ f hf
    have hd : A μ.conjugate μ.conjugate = partitionCandidateEigenvalue μ := by
      simpa only [Nat.Partition.conjugate_conjugate] using macdonaldDParameterMatrix_one_diagonal n μ.conjugate
    rw [← hd] at he
    exact posetTriangular_eigenvector_support A hA
      (macdonaldDParameterMatrix_one_diagonal_injective n) _ μ.conjugate he ν hν

theorem D0_eigenvector_tParameterComplete_leading_ne_zero (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val) (hf0 : f ≠ 0) :
    (parameterCompleteBasis 1 n).repr f μ.conjugate ≠ 0 := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction := macdonaldDParameterMatrix 1 0 n
    have hA : ∀ i j, A i j ≠ 0 → j ≤ i := fun i j hij =>
      macdonaldDParameterMatrix_dominance 1 n i j hij
    have he := D0_parameterComplete_coordinates_eigenvalue_at 1 n μ f hf
    have hd : A μ.conjugate μ.conjugate = partitionCandidateEigenvalue μ := by
      simpa only [Nat.Partition.conjugate_conjugate] using macdonaldDParameterMatrix_one_diagonal n μ.conjugate
    rw [← hd] at he
    have hv0 : (fun ν => (parameterCompleteBasis 1 n).repr f ν) ≠ 0 := by
      intro hz
      apply hf0
      apply (parameterCompleteBasis 1 n).repr.injective
      rw [map_zero]
      ext ν
      exact congrFun hz ν
    exact posetTriangular_eigenvector_leading_ne_zero A hA
      (macdonaldDParameterMatrix_one_diagonal_injective n) _ μ.conjugate he hv0

theorem D0MonicEigenbasis_t_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (parameterCompleteBasis 1 n).repr (D0MonicEigenbasis n μ) ν ≠ 0) :
    partitionDominanceLE μ.conjugate ν :=
  D0_eigenvector_tParameterComplete_support n μ (D0MonicEigenbasis n μ)
    (D0MonicEigenbasis_eigenvalue n μ) ν hν

theorem D0MonicEigenbasis_t_leading_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    (parameterCompleteBasis 1 n).repr (D0MonicEigenbasis n μ) μ.conjugate ≠ 0 := by
  with_unfolding_all
    exact D0_eigenvector_tParameterComplete_leading_ne_zero n μ (D0MonicEigenbasis n μ)
      (D0MonicEigenbasis_eigenvalue n μ) ((D0MonicEigenbasis n).ne_zero μ)

theorem D0MonicEigenbasis_t_eq_sum_dominating (n : ℕ) (μ : Nat.Partition n) :
    (D0MonicEigenbasis n μ).val =
      ∑ ν : Nat.Partition n with partitionDominanceLE μ.conjugate ν,
        (parameterCompleteBasis 1 n).repr (D0MonicEigenbasis n μ) ν • parameterCompleteProduct 1 ν := by
  classical
  rw [eq_sum_parameterCompleteProduct 1 n (D0MonicEigenbasis n μ)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ν _ hnot
  have hc : (parameterCompleteBasis 1 n).repr (D0MonicEigenbasis n μ) ν = 0 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, D0MonicEigenbasis_t_support n μ ν hn⟩)
  rw [hc, zero_smul]

theorem D0MonicEigenbasis_q_scaled_complete_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (completeBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
        (D0MonicEigenbasis n μ)) ν ≠ 0) : partitionDominanceLE μ ν := by
  apply D0MonicEigenbasis_support n μ ν
  rwa [parameterCompleteBasis_repr]

theorem D0MonicEigenbasis_t_scaled_complete_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (completeBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n
        (D0MonicEigenbasis n μ)) ν ≠ 0) : partitionDominanceLE μ.conjugate ν := by
  apply D0MonicEigenbasis_t_support n μ ν
  rwa [parameterCompleteBasis_repr]

end LeanSF.CoefficientField
