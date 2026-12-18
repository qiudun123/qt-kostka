module

public import SymmetricFunctions.DifferenceWeightEvaluation
public import SymmetricFunctions.IndependentPolynomialEvaluation

/-! A genuine polynomial action clears the full finite difference expression at independent fraction-field variables. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {σ : Type*} [DecidableEq σ]

noncomputable def clearedDifferenceAction (K : Type*) [CommRing K]
    (s : Finset σ) (a b : K) (P : MvPolynomial σ K) :
    MvPolynomial σ K :=
  MvPolynomial.C (b ^ s.card) * (commonDifferenceDenominator s MvPolynomial.X * P) +
    ∑ i ∈ s, MvPolynomial.C (1 - b) *
      (clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i * variableRescale i a P)

theorem aeval_clearedDifferenceAction (K : Type*) [Field K]
    (s : Finset σ) (a b : K) (P : MvPolynomial σ K) :
    MvPolynomial.aeval (independentNode K) (clearedDifferenceAction K s a b P) =
      commonDifferenceDenominator s (independentNode K) *
        ((algebraMap K (FractionRing (MvPolynomial σ K)) b) ^ s.card *
          MvPolynomial.aeval (independentNode K) P +
        ∑ i ∈ s, ((1 - algebraMap K (FractionRing (MvPolynomial σ K)) b) *
          differenceWeight s (independentNode K) (algebraMap K (FractionRing (MvPolynomial σ K)) b) i) *
          MvPolynomial.aeval (Function.update (independentNode K) i
            (algebraMap K (FractionRing (MvPolynomial σ K)) a * independentNode K i)) P) := by
  simp only [clearedDifferenceAction, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
    map_pow, map_sub, map_one, aeval_commonDifferenceDenominator, aeval_clearedDifferenceWeight,
    independentNode_variableRescale]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← commonDenominator_mul_differenceWeight s (independentNode K)
      (algebraMap K (FractionRing (MvPolynomial σ K)) b) independentNode_injective.injOn i hi]
    ring

end LeanSF.FiniteKernel
