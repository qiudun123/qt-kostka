module

public import SymmetricFunctions.MacdonaldD0Spectrum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # A partition-indexed eigenbasis of the homogeneous Macdonald D0 operator

The classical modified Macdonald basis and its normalization interfaces are
provided separately in `SymmetricFunctions.ModifiedMacdonaldBasis`.
-/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction Module

noncomputable def D0PartitionEigenvector (n : ℕ) (μ : Nat.Partition n) :
    homogeneousSubmodule RationalFunction n :=
  Classical.choose (D0SpectralEnd_hasEigenvalue n μ).exists_hasEigenvector

theorem D0PartitionEigenvector_isEigenvector (n : ℕ) (μ : Nat.Partition n) :
    (D0SpectralEnd n).HasEigenvector (partitionCandidateEigenvalue μ) (D0PartitionEigenvector n μ) :=
  Classical.choose_spec (D0SpectralEnd_hasEigenvalue n μ).exists_hasEigenvector

theorem D0PartitionEigenvector_linearIndependent (n : ℕ) :
    D0SpectralIndependent n (D0PartitionEigenvector n) :=
  (D0SpectralEnd n).eigenvectors_linearIndependent' (partitionCandidateEigenvalue (n := n))
    (partitionCandidateEigenvalue_injective n) (D0PartitionEigenvector n) (D0PartitionEigenvector_isEigenvector n)

noncomputable def D0PartitionEigenbasis (n : ℕ) :
    D0SpectralBasis n := by
  with_unfolding_all
    exact basisOfLinearIndependentOfCardEqFinrank' (D0PartitionEigenvector n)
      (D0PartitionEigenvector_linearIndependent n) (Module.finrank_eq_card_basis (parameterCompleteBasis 0 n)).symm

theorem D0PartitionEigenbasis_apply (n : ℕ) (μ : Nat.Partition n) :
    D0PartitionEigenbasis n μ = D0PartitionEigenvector n μ := by
  with_unfolding_all
    simp only [D0PartitionEigenbasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem D0PartitionEigenbasis_isEigenvector (n : ℕ) (μ : Nat.Partition n) :
    (D0SpectralEnd n).HasEigenvector (partitionCandidateEigenvalue μ) (D0PartitionEigenbasis n μ) := by
  rw [D0PartitionEigenbasis_apply]
  exact D0PartitionEigenvector_isEigenvector n μ

theorem D0PartitionEigenbasis_eigenvalue (n : ℕ) (μ : Nat.Partition n) :
    D0 (D0PartitionEigenbasis n μ).val =
      partitionCandidateEigenvalue μ • (D0PartitionEigenbasis n μ).val := by
  with_unfolding_all
    have h := Module.End.mem_eigenspace_iff.mp (D0PartitionEigenbasis_isEigenvector n μ).1
    have hc := congrArg Subtype.val h
    simpa only [D0SpectralEnd_coe, Submodule.coe_smul] using hc

end LeanSF.CoefficientField
