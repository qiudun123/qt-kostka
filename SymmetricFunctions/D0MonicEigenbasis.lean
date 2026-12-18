module

public import SymmetricFunctions.D0EigenvectorCoordinates
public import Mathlib.LinearAlgebra.Basis.SMul
import all Mathlib.RingTheory.OreLocalization.Basic

/-! A uniquely normalized actual D0 basis: its leading q-divided-complete coordinate is one. This convention is not asserted to be classical modified Macdonald normalization. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def D0MonicEigenbasis (n : ℕ) : D0SpectralBasis n := by
  with_unfolding_all
    exact (D0PartitionEigenbasis n).isUnitSMul
      (w := fun μ => ((parameterCompleteBasis 0 n).repr (D0PartitionEigenbasis n μ) μ)⁻¹)
      (fun μ => isUnit_iff_ne_zero.mpr
        (inv_ne_zero (D0PartitionEigenbasis_parameterComplete_leading_ne_zero n μ)))

theorem D0MonicEigenbasis_apply (n : ℕ) (μ : Nat.Partition n) :
    D0MonicEigenbasis n μ =
      ((parameterCompleteBasis 0 n).repr (D0PartitionEigenbasis n μ) μ)⁻¹ •
        D0PartitionEigenbasis n μ := by
  with_unfolding_all
    exact Module.Basis.isUnitSMul_apply _ μ

theorem D0MonicEigenbasis_coe (n : ℕ) (μ : Nat.Partition n) :
    (D0MonicEigenbasis n μ).val =
      ((parameterCompleteBasis 0 n).repr (D0PartitionEigenbasis n μ) μ)⁻¹ •
        (D0PartitionEigenbasis n μ).val := by
  with_unfolding_all
    rw [D0MonicEigenbasis_apply]
    rfl

theorem D0MonicEigenbasis_eigenvalue (n : ℕ) (μ : Nat.Partition n) :
    D0 (D0MonicEigenbasis n μ).val =
      partitionCandidateEigenvalue μ • (D0MonicEigenbasis n μ).val := by
  with_unfolding_all
    rw [D0MonicEigenbasis_coe, map_smul, D0PartitionEigenbasis_eigenvalue,
      smul_smul, smul_smul, mul_comm]

@[simp] theorem D0MonicEigenbasis_leading (n : ℕ) (μ : Nat.Partition n) :
    (parameterCompleteBasis 0 n).repr (D0MonicEigenbasis n μ) μ = 1 := by
  with_unfolding_all
    rw [D0MonicEigenbasis_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ (D0PartitionEigenbasis_parameterComplete_leading_ne_zero n μ)]

theorem D0MonicEigenbasis_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (parameterCompleteBasis 0 n).repr (D0MonicEigenbasis n μ) ν ≠ 0) :
    partitionDominanceLE μ ν :=
  D0_eigenvector_parameterComplete_support n μ (D0MonicEigenbasis n μ)
    (D0MonicEigenbasis_eigenvalue n μ) ν hν

theorem D0MonicEigenbasis_eq_sum_dominating (n : ℕ) (μ : Nat.Partition n) :
    (D0MonicEigenbasis n μ).val =
      ∑ ν : Nat.Partition n with partitionDominanceLE μ ν,
        (parameterCompleteBasis 0 n).repr (D0MonicEigenbasis n μ) ν • parameterCompleteProduct 0 ν := by
  classical
  rw [eq_sum_parameterCompleteProduct 0 n (D0MonicEigenbasis n μ)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ν _ hnot
  have hc : (parameterCompleteBasis 0 n).repr (D0MonicEigenbasis n μ) ν = 0 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, D0MonicEigenbasis_support n μ ν hn⟩)
  rw [hc, zero_smul]

theorem D0MonicEigenbasis_unique (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val)
    (hc : (parameterCompleteBasis 0 n).repr f μ = 1) : f = D0MonicEigenbasis n μ :=
  D0_eigenvector_eq_of_parameterComplete_leading n μ f (D0MonicEigenbasis n μ)
    hf (D0MonicEigenbasis_eigenvalue n μ) (hc.trans (D0MonicEigenbasis_leading n μ).symm)

theorem D0_eigenvector_eq_leading_smul_monic (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val) :
    f = (parameterCompleteBasis 0 n).repr f μ • D0MonicEigenbasis n μ := by
  with_unfolding_all
    apply D0_eigenvector_eq_of_parameterComplete_leading n μ f _ hf
    · change D0 ((parameterCompleteBasis 0 n).repr f μ • (D0MonicEigenbasis n μ).val) = _
      simp only [Submodule.coe_smul]
      rw [map_smul, D0MonicEigenbasis_eigenvalue, smul_smul, smul_smul, mul_comm]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, D0MonicEigenbasis_leading, mul_one]

end LeanSF.CoefficientField
