module

public import SymmetricFunctions.D0PartitionEigenbasis
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Star orthogonality and nonzero norms of the actual D0 eigenbasis. No classical normalization or hook norm formula is assumed. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem D0PartitionEigenbasis_starForm_orthogonal (n : ℕ) (μ ν : Nat.Partition n)
    (hμν : μ ≠ ν) :
    starForm (D0PartitionEigenbasis n μ).val (D0PartitionEigenbasis n ν).val = 0 := by
  with_unfolding_all
    have h := D0_star_adjoint (D0PartitionEigenbasis n μ).val
      (D0PartitionEigenbasis n ν).val
    rw [D0PartitionEigenbasis_eigenvalue, D0PartitionEigenbasis_eigenvalue] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have hz : (partitionCandidateEigenvalue μ - partitionCandidateEigenvalue ν) *
        starForm (D0PartitionEigenbasis n μ).val (D0PartitionEigenbasis n ν).val = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr (fun he => hμν (partitionCandidateEigenvalue_injective n he)))

theorem D0PartitionEigenbasis_starPairing_orthogonal (n : ℕ) (μ ν : Nat.Partition n)
    (hμν : μ ≠ ν) :
    starPairing n (D0PartitionEigenbasis n μ) (D0PartitionEigenbasis n ν) = 0 := by
  rw [← starForm_homogeneous]
  exact D0PartitionEigenbasis_starForm_orthogonal n μ ν hμν

noncomputable def D0PartitionEigenNorm (n : ℕ) (μ : Nat.Partition n) : RationalFunction :=
  starPairing n (D0PartitionEigenbasis n μ) (D0PartitionEigenbasis n μ)

theorem D0PartitionEigenNorm_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    D0PartitionEigenNorm n μ ≠ 0 := by
  with_unfolding_all
    intro hnorm
    have hzero : ∀ g : homogeneousSubmodule RationalFunction n,
        starPairing n (D0PartitionEigenbasis n μ) g = 0 := by
      intro g
      rw [← (D0PartitionEigenbasis n).sum_repr g]
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro ν _
      by_cases he : μ = ν
      · subst ν
        change _ * D0PartitionEigenNorm n μ = 0
        rw [hnorm, mul_zero]
      · rw [D0PartitionEigenbasis_starPairing_orthogonal n μ ν he, mul_zero]
    exact (D0PartitionEigenbasis n).ne_zero μ ((starPairing_nondegenerate n).1 _ hzero)

theorem D0PartitionEigenbasis_starPairing (n : ℕ) (μ ν : Nat.Partition n) :
    starPairing n (D0PartitionEigenbasis n μ) (D0PartitionEigenbasis n ν) =
      if μ = ν then D0PartitionEigenNorm n μ else 0 := by
  classical
  split_ifs with h
  · subst ν
    rfl
  · exact D0PartitionEigenbasis_starPairing_orthogonal n μ ν h

end LeanSF.CoefficientField
