module

public import SymmetricFunctions.SimpleSpectrumProjection
public import SymmetricFunctions.MacdonaldNormalization
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual canonical spectral projectors of original D0, with Lagrange operator formulas, inverse-free cleared formulas, and normalization witness transport. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

abbrev D0SpectralEndomorphism (n : ℕ) :=
  @Module.End RationalFunction (homogeneousSubmodule RationalFunction n)
    (inferInstance : CommRing RationalFunction).toCommSemiring.toSemiring
    (inferInstance : AddCommGroup (homogeneousSubmodule RationalFunction n)).toAddCommMonoid
    (D0SpectralModule n)

noncomputable def D0SpectralProjection (n : ℕ) (μ : Nat.Partition n) : D0SpectralEndomorphism n := by
  with_unfolding_all
    exact basisCoordinateProjection (D0MonicEigenbasis n) μ

theorem D0SpectralProjection_apply (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    D0SpectralProjection n μ f = (D0MonicEigenbasis n).repr f μ • D0MonicEigenbasis n μ := by
  with_unfolding_all
    exact basisCoordinateProjection_apply (D0MonicEigenbasis n) μ f

theorem D0SpectralEnd_monic_eigenvalue (n : ℕ) (μ : Nat.Partition n) :
    D0SpectralEnd n (D0MonicEigenbasis n μ) =
      partitionCandidateEigenvalue μ • D0MonicEigenbasis n μ := by
  with_unfolding_all
    apply Subtype.ext
    rw [D0SpectralEnd_coe, Submodule.coe_smul]
    exact D0MonicEigenbasis_eigenvalue n μ

theorem D0SpectralProjection_aeval (n : ℕ) (μ : Nat.Partition n) :
    D0SpectralProjection n μ =
      Polynomial.aeval (D0SpectralEnd n)
        (Lagrange.basis Finset.univ (partitionCandidateEigenvalue (n := n)) μ) := by
  with_unfolding_all
    exact (aeval_lagrange_eq_basisCoordinateProjection (D0MonicEigenbasis n) (D0SpectralEnd n)
      (partitionCandidateEigenvalue (n := n)) (partitionCandidateEigenvalue_injective n)
      (D0SpectralEnd_monic_eigenvalue n) μ).symm

theorem D0SpectralProjection_monic (n : ℕ) (μ ν : Nat.Partition n) :
    D0SpectralProjection n μ (D0MonicEigenbasis n ν) =
      if ν = μ then D0MonicEigenbasis n μ else 0 := by
  with_unfolding_all
    exact basisCoordinateProjection_basis (D0MonicEigenbasis n) μ ν

theorem D0SpectralProjection_idempotent (n : ℕ) (μ : Nat.Partition n) :
    D0SpectralProjection n μ * D0SpectralProjection n μ = D0SpectralProjection n μ := by
  with_unfolding_all
    exact basisCoordinateProjection_idempotent (D0MonicEigenbasis n) μ

theorem D0SpectralProjection_mul_eq_zero (n : ℕ) (μ ν : Nat.Partition n) (hμν : μ ≠ ν) :
    D0SpectralProjection n μ * D0SpectralProjection n ν = 0 := by
  with_unfolding_all
    exact basisCoordinateProjection_comp_eq_zero (D0MonicEigenbasis n) μ ν hμν

theorem sum_D0SpectralProjection (n : ℕ) :
    (∑ μ : Nat.Partition n, D0SpectralProjection n μ) = 1 := by
  with_unfolding_all
    exact sum_basisCoordinateProjection (D0MonicEigenbasis n)

@[expose] noncomputable def D0SpectralDifferenceProduct (n : ℕ) (μ : Nat.Partition n) : RationalFunction :=
  ∏ ν ∈ Finset.univ.erase μ, (partitionCandidateEigenvalue μ - partitionCandidateEigenvalue ν)

theorem D0SpectralDifferenceProduct_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    D0SpectralDifferenceProduct n μ ≠ 0 :=
  simpleSpectrum_differenceProduct_ne_zero (partitionCandidateEigenvalue (n := n))
    (partitionCandidateEigenvalue_injective n) μ

noncomputable def D0ClearedProjection (n : ℕ) (μ : Nat.Partition n) : D0SpectralEndomorphism n :=
  Polynomial.aeval (D0SpectralEnd n)
    (∏ ν ∈ Finset.univ.erase μ, (Polynomial.X - Polynomial.C (partitionCandidateEigenvalue ν)))

theorem D0ClearedProjection_eq (n : ℕ) (μ : Nat.Partition n) :
    D0ClearedProjection n μ = D0SpectralDifferenceProduct n μ • D0SpectralProjection n μ := by
  with_unfolding_all
    exact aeval_cleared_eq_basisCoordinateProjection (D0MonicEigenbasis n) (D0SpectralEnd n)
      (partitionCandidateEigenvalue (n := n)) (D0SpectralEnd_monic_eigenvalue n) μ

theorem D0SpectralProjection_normalization (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    macdonaldNormalization n (D0SpectralProjection n μ f) =
      (D0MonicEigenbasis n).repr f μ * macdonaldNormalization n (D0MonicEigenbasis n μ) := by
  with_unfolding_all
    rw [D0SpectralProjection_apply, map_smul, smul_eq_mul]

theorem D0ClearedProjection_normalization (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    macdonaldNormalization n (D0ClearedProjection n μ f) =
      D0SpectralDifferenceProduct n μ * (D0MonicEigenbasis n).repr f μ *
        macdonaldNormalization n (D0MonicEigenbasis n μ) := by
  with_unfolding_all
    rw [D0ClearedProjection_eq, LinearMap.smul_apply, map_smul, smul_eq_mul,
      D0SpectralProjection_normalization, mul_assoc]

theorem macdonaldNormalization_monic_ne_zero_of_clearedWitness (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : macdonaldNormalization n (D0ClearedProjection n μ f) ≠ 0) :
    macdonaldNormalization n (D0MonicEigenbasis n μ) ≠ 0 := by
  intro hn
  apply hf
  rw [D0ClearedProjection_normalization, hn, mul_zero]

end LeanSF.CoefficientField
