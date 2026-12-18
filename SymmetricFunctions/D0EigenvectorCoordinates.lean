module

public import SymmetricFunctions.D0PartitionEigenbasis
public import SymmetricFunctions.PosetTriangularEigenvectors
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual divided-complete coordinates of arbitrary original D0 eigenvectors: dominance support, a nonzero leading coordinate, and uniqueness from that coordinate. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction
open scoped Matrix

theorem D0_parameterComplete_coordinates_eigenvalue_at (i : Fin 2) (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val) :
    macdonaldDParameterMatrix i 0 n *ᵥ
        (fun ν => (parameterCompleteBasis i n).repr f ν) =
      partitionCandidateEigenvalue μ • (fun ν => (parameterCompleteBasis i n).repr f ν) := by
  with_unfolding_all
    have he : macdonaldDHomogeneous 0 n f = partitionCandidateEigenvalue μ • f := by
      apply Subtype.ext
      simpa only [macdonaldDHomogeneous_coe, Submodule.coe_smul, D0] using hf
    change LinearMap.toMatrix (parameterCompleteBasis i n) (parameterCompleteBasis i n)
      (macdonaldDHomogeneous 0 n) *ᵥ _ = _
    rw [LinearMap.toMatrix_mulVec_repr, he]
    ext ν
    simp only [map_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul]

theorem D0_parameterComplete_coordinates_eigenvalue (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val) :
    macdonaldDParameterMatrix (0 : Fin 2) 0 n *ᵥ
        (fun ν => (parameterCompleteBasis 0 n).repr f ν) =
      partitionCandidateEigenvalue μ • (fun ν => (parameterCompleteBasis 0 n).repr f ν) :=
  D0_parameterComplete_coordinates_eigenvalue_at 0 n μ f hf

theorem D0_eigenvector_parameterComplete_support (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val)
    (ν : Nat.Partition n) (hν : (parameterCompleteBasis 0 n).repr f ν ≠ 0) :
    partitionDominanceLE μ ν := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction := macdonaldDParameterMatrix 0 0 n
    have hA : ∀ i j, A i j ≠ 0 → j ≤ i := fun i j hij =>
      macdonaldDParameterMatrix_dominance 0 n i j hij
    have he := D0_parameterComplete_coordinates_eigenvalue n μ f hf
    rw [← macdonaldDParameterMatrix_zero_diagonal n μ] at he
    exact posetTriangular_eigenvector_support A hA
      (macdonaldDParameterMatrix_zero_diagonal_injective n) _ μ he ν hν

theorem D0_eigenvector_parameterComplete_leading_ne_zero (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val) (hf0 : f ≠ 0) :
    (parameterCompleteBasis 0 n).repr f μ ≠ 0 := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction := macdonaldDParameterMatrix 0 0 n
    have hA : ∀ i j, A i j ≠ 0 → j ≤ i := fun i j hij =>
      macdonaldDParameterMatrix_dominance 0 n i j hij
    have he := D0_parameterComplete_coordinates_eigenvalue n μ f hf
    rw [← macdonaldDParameterMatrix_zero_diagonal n μ] at he
    have hv0 : (fun ν => (parameterCompleteBasis 0 n).repr f ν) ≠ 0 := by
      intro hz
      apply hf0
      apply (parameterCompleteBasis 0 n).repr.injective
      rw [map_zero]
      ext ν
      exact congrFun hz ν
    exact posetTriangular_eigenvector_leading_ne_zero A hA
      (macdonaldDParameterMatrix_zero_diagonal_injective n) _ μ he hv0

theorem D0_eigenvector_eq_of_parameterComplete_leading (n : ℕ) (μ : Nat.Partition n)
    (f g : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val)
    (hg : D0 g.val = partitionCandidateEigenvalue μ • g.val)
    (hc : (parameterCompleteBasis 0 n).repr f μ = (parameterCompleteBasis 0 n).repr g μ) : f = g := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction := macdonaldDParameterMatrix 0 0 n
    have hA : ∀ i j, A i j ≠ 0 → j ≤ i := fun i j hij =>
      macdonaldDParameterMatrix_dominance 0 n i j hij
    have hef := D0_parameterComplete_coordinates_eigenvalue n μ f hf
    have heg := D0_parameterComplete_coordinates_eigenvalue n μ g hg
    rw [← macdonaldDParameterMatrix_zero_diagonal n μ] at hef heg
    have he := posetTriangular_eigenvector_eq_of_leading A hA
      (macdonaldDParameterMatrix_zero_diagonal_injective n) _ _ μ hef heg hc
    apply (parameterCompleteBasis 0 n).repr.injective
    ext ν
    exact congrFun he ν

theorem D0PartitionEigenbasis_parameterComplete_leading_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    (parameterCompleteBasis 0 n).repr (D0PartitionEigenbasis n μ) μ ≠ 0 := by
  with_unfolding_all
    exact D0_eigenvector_parameterComplete_leading_ne_zero n μ (D0PartitionEigenbasis n μ)
      (D0PartitionEigenbasis_eigenvalue n μ) ((D0PartitionEigenbasis n).ne_zero μ)

end LeanSF.CoefficientField
