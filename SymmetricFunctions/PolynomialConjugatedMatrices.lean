module

public import SymmetricFunctions.PolynomialConjugatedModes
public import SymmetricFunctions.CompleteBasisBaseChange
public import SymmetricFunctions.MacdonaldDMatrices

/-! Genuine Q[q,t] matrices in the ordinary complete bases map to the original divided-complete D matrices. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterConjugatedDMatrix (i : Fin 2) (k : ℤ) (n : ℕ) :
    Matrix (Nat.Partition ((n : ℤ) + k).toNat) (Nat.Partition n) ParameterPolynomial :=
  LinearMap.toMatrix (completeBasis ParameterPolynomial n)
    (completeBasis ParameterPolynomial ((n : ℤ) + k).toNat) (homogeneousParameterConjugatedD i k n)

theorem parameterConjugatedDMatrix_apply_eq_coeff (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    parameterConjugatedDMatrix i k n μ ν =
      (omega ParameterPolynomial (parameterConjugatedD i k (completeProduct ParameterPolynomial ν))).coeff
        (partitionExponent μ) := by
  rw [parameterConjugatedDMatrix, LinearMap.toMatrix_apply, completeBasis_repr_eq_coeff,
    homogeneousParameterConjugatedD_coe, completeBasis_eq_product]

theorem polynomialEmbedding_parameterConjugatedDMatrix (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    algebraMap ParameterPolynomial RationalFunction (parameterConjugatedDMatrix i k n μ ν) =
      macdonaldDParameterMatrix i k n μ ν := by
  rw [parameterConjugatedDMatrix_apply_eq_coeff, macdonaldDParameterMatrix_apply_eq_coeff,
    parameterCompleteCoordinates_apply]
  have h := congrArg (fun p : Symmetric => p.coeff (partitionExponent μ))
    (coefficientBaseChange_omega ParameterPolynomial RationalFunction
      (parameterConjugatedD i k (completeProduct ParameterPolynomial ν)))
  rw [coefficientBaseChange_parameterConjugatedD, coefficientBaseChange_completeProduct] at h
  exact h

theorem parameterConjugatedDMatrix_eq_zero (i : Fin 2) (k : ℤ) (n : ℕ)
    (hnk : (n : ℤ) + k < 0) : parameterConjugatedDMatrix i k n = 0 := by
  ext μ ν
  rw [parameterConjugatedDMatrix_apply_eq_coeff,
    parameterConjugatedD_eq_zero_of_degree_lt i k (completeProduct_isHomogeneous ParameterPolynomial ν) hnk,
    map_zero, AddMonoidAlgebra.coeff_zero]
  rfl

end LeanSF.CoefficientField
