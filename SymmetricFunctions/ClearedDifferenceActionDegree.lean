module

public import SymmetricFunctions.ClearedDifferenceAction
public import SymmetricFunctions.PolynomialDifferenceWeights
public import SymmetricFunctions.WeightedDiagonalSubstitution

/-! The actual cleared finite difference action has the same weighted degree bound as multiplication by its common denominator. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open PolynomialWeight

theorem weightedDegree_clearedDifferenceAction_le (K : Type*) [Field K] {σ : Type*} [DecidableEq σ]
    (w : σ → ℕ) (s : Finset σ) (a b : K) (P : MvPolynomial σ K) :
    MvPolynomial.weightedTotalDegree w (clearedDifferenceAction K s a b P) ≤
      MvPolynomial.weightedTotalDegree w
        (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ K)) +
        MvPolynomial.weightedTotalDegree w P := by
  rw [clearedDifferenceAction]
  apply (weightedTotalDegree_add_le K w _ _).trans
  apply max_le
  · exact (weightedTotalDegree_C_mul_le K w _ _).trans (weightedTotalDegree_mul_le K w _ _)
  · apply weightedTotalDegree_sum_le K w s
    intro i hi
    exact (weightedTotalDegree_C_mul_le K w _ _).trans
      ((weightedTotalDegree_mul_le K w _ _).trans
        (Nat.add_le_add (weightedDegree_clearedDifferenceWeight_le K w s b i hi)
          (weightedTotalDegree_variableRescale_le w i a P)))

end LeanSF.FiniteKernel
