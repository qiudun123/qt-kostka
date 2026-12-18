module

public import SymmetricFunctions.HomogeneousVertexOperator
public import SymmetricFunctions.ParameterProductComputation
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual all-degree D-mode matrices and finite recursive coefficient formulas in divided-complete bases. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def macdonaldDHomogeneous (k : ℤ) (n : ℕ) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction]
      homogeneousSubmodule RationalFunction ((n : ℤ) + k).toNat :=
  homogeneousVertexOperator RationalFunction denominatorUnit k n

theorem macdonaldDHomogeneous_coe (k : ℤ) (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (macdonaldDHomogeneous k n f).val = macdonaldD k f.val := rfl

theorem macdonaldDHomogeneous_eq_zero (k : ℤ) (n : ℕ) (hnk : (n : ℤ) + k < 0) :
    macdonaldDHomogeneous k n = 0 :=
  homogeneousVertexOperator_eq_zero RationalFunction denominatorUnit k n hnk

theorem D0Homogeneous_eq_macdonaldDHomogeneous (n : ℕ) : D0Homogeneous n = macdonaldDHomogeneous 0 n := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [D0Homogeneous_eq_D0, macdonaldDHomogeneous_coe]
  rfl

noncomputable def macdonaldDParameterMatrix (i : Fin 2) (k : ℤ) (n : ℕ) :
    Matrix (Nat.Partition ((n : ℤ) + k).toNat) (Nat.Partition n) RationalFunction := by
  classical
  exact LinearMap.toMatrix (parameterCompleteBasis i n)
    (parameterCompleteBasis i ((n : ℤ) + k).toNat) (macdonaldDHomogeneous k n)

theorem macdonaldDParameterMatrix_apply_eq_coeff (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    macdonaldDParameterMatrix i k n μ ν = (parameterCompleteCoordinates i
      (macdonaldD k (parameterCompleteProduct i ν))).coeff (partitionExponent μ) := by
  classical
  rw [macdonaldDParameterMatrix, LinearMap.toMatrix_apply, parameterCompleteBasis_repr_eq_coeff,
    macdonaldDHomogeneous_coe, parameterCompleteBasis_eq_product]

theorem macdonaldDParameterMatrix_apply_eq_recursion (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    macdonaldDParameterMatrix i k n μ ν =
      (parameterProductMode i (List.ofFn (partitionRow ν)) k).coeff (partitionExponent μ) := by
  rw [macdonaldDParameterMatrix_apply_eq_coeff, parameterProductMode_partition]

theorem macdonaldDParameterMatrix_eq_zero (i : Fin 2) (k : ℤ) (n : ℕ)
    (hnk : (n : ℤ) + k < 0) : macdonaldDParameterMatrix i k n = 0 := by
  classical
  rw [macdonaldDParameterMatrix, macdonaldDHomogeneous_eq_zero k n hnk, map_zero]

theorem macdonaldD_parameterCompleteProduct_eq_sum (i : Fin 2) (k : ℤ) (n : ℕ) (ν : Nat.Partition n) :
    macdonaldD k (parameterCompleteProduct i ν) = ∑ μ : Nat.Partition ((n : ℤ) + k).toNat,
      macdonaldDParameterMatrix i k n μ ν • parameterCompleteProduct i μ := by
  classical
  have h := eq_sum_parameterCompleteProduct i ((n : ℤ) + k).toNat
    (macdonaldDHomogeneous k n (parameterCompleteBasis i n ν))
  rw [macdonaldDHomogeneous_coe, parameterCompleteBasis_eq_product] at h
  simpa only [macdonaldDParameterMatrix, LinearMap.toMatrix_apply] using h

end LeanSF.CoefficientField
