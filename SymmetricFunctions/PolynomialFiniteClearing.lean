module

public import SymmetricFunctions.PolynomialConjugatedMatrices
public import SymmetricFunctions.FiniteClearingBaseChange
public import SymmetricFunctions.FiniteMacdonaldClearing
public import SymmetricFunctions.MonomialNaturality

/-! The original concrete finite D0 matrix clearing identity descends faithfully to Q[q,t]. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

theorem parameterConjugatedDMatrix_cleared (σ : Type*) [Fintype σ] [DecidableEq σ]
    (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    commonDifferenceDenominator Finset.univ (MvPolynomial.X : σ → MvPolynomial σ ParameterPolynomial) *
      (∑ ν : Nat.Partition n, MvPolynomial.C (parameterConjugatedDMatrix i 0 n μ ν) *
        MvPolynomial.msymm σ ParameterPolynomial ν) =
    clearedDifferenceAction ParameterPolynomial (Finset.univ : Finset σ)
      (MvPolynomial.X i) (MvPolynomial.X i.rev) (MvPolynomial.msymm σ ParameterPolynomial μ) := by
  apply MvPolynomial.map_injective (algebraMap ParameterPolynomial RationalFunction) polynomialEmbedding_injective
  simpa only [map_mul, map_sum, MvPolynomial.map_C, map_commonDifferenceDenominator_X,
    polynomialEmbedding_parameterConjugatedDMatrix, map_msymm, map_clearedDifferenceAction, parameter] using
    finiteMacdonaldDifference_matrix_cleared σ i μ

end LeanSF.CoefficientField
