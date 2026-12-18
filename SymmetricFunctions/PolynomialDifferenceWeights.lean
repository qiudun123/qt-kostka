module

public import SymmetricFunctions.ClearedDifferenceWeights
public import SymmetricFunctions.WeightedDegreeBounds

/-! Actual polynomial common denominators are nonzero, and every cleared difference weight has at most their weighted degree. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open PolynomialWeight

variable (R : Type*) [CommRing R] [IsDomain R] {σ : Type*} [DecidableEq σ]

theorem polynomial_differenceDenominator_ne_zero (s : Finset σ) (i : σ) (hi : i ∈ s) :
    differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) i ≠ 0 :=
  differenceDenominator_ne_zero s MvPolynomial.X MvPolynomial.X_injective.injOn i hi

theorem polynomial_commonDifferenceDenominator_ne_zero (s : Finset σ) :
    commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) ≠ 0 :=
  commonDifferenceDenominator_ne_zero s MvPolynomial.X MvPolynomial.X_injective.injOn

theorem weightedDegree_differenceDenominator (w : σ → ℕ) (s : Finset σ) (i : σ) :
    MvPolynomial.weightedTotalDegree w
        (differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) i) =
      ∑ j ∈ s.erase i, max (w i) (w j) := by
  rw [differenceDenominator, weightedTotalDegree_prod R w]
  · apply Finset.sum_congr rfl
    intro j hj
    exact weightedTotalDegree_X_sub_X R w (Ne.symm (Finset.mem_erase.mp hj).1)
  · intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (MvPolynomial.X_injective h).symm)

theorem weightedDegree_differenceNumerator_le (w : σ → ℕ) (s : Finset σ) (b : R) (i : σ) :
    MvPolynomial.weightedTotalDegree w
        (differenceNumerator s MvPolynomial.X (MvPolynomial.C b) i) ≤
      MvPolynomial.weightedTotalDegree w
        (differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) i) := by
  rw [weightedDegree_differenceDenominator, differenceNumerator]
  exact (weightedTotalDegree_prod_le R w _ _).trans
    (Finset.sum_le_sum (fun j _ => weightedTotalDegree_X_sub_C_mul_X_le R w i j b))

theorem weightedDegree_commonDifferenceDenominator (w : σ → ℕ) (s : Finset σ) :
    MvPolynomial.weightedTotalDegree w
        (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, max (w i) (w j) := by
  rw [commonDifferenceDenominator, weightedTotalDegree_prod R w _ _
    (fun i hi => polynomial_differenceDenominator_ne_zero R s i hi)]
  apply Finset.sum_congr rfl
  exact fun i _ => weightedDegree_differenceDenominator R w s i

theorem weightedDegree_clearedDifferenceWeight_le (w : σ → ℕ) (s : Finset σ) (b : R)
    (i : σ) (hi : i ∈ s) :
    MvPolynomial.weightedTotalDegree w (clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i) ≤
      MvPolynomial.weightedTotalDegree w
        (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)) := by
  have hrest : (∏ j ∈ s.erase i,
      differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj =>
      polynomial_differenceDenominator_ne_zero R s j (Finset.mem_erase.mp hj).2)
  have hc : MvPolynomial.weightedTotalDegree w
      (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)) =
      MvPolynomial.weightedTotalDegree w (differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) i) +
      MvPolynomial.weightedTotalDegree w
        (∏ j ∈ s.erase i, differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) j) := by
    rw [commonDifferenceDenominator_factor s MvPolynomial.X i hi,
      weightedTotalDegree_mul R w (polynomial_differenceDenominator_ne_zero R s i hi) hrest]
  rw [clearedDifferenceWeight, hc]
  exact (weightedTotalDegree_mul_le R w _ _).trans
    (Nat.add_le_add_right (weightedDegree_differenceNumerator_le R w s b i) _)

end LeanSF.FiniteKernel
