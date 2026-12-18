module

public import SymmetricFunctions.WeightedPolynomialDegree
public import SymmetricFunctions.PolynomialTopCoefficients

/-! Exact highest weighted components at proved degree bounds, with nonzero actual highest components. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

variable (R : Type*) [CommSemiring R] {σ : Type*}

theorem weightedComponent_mul_of_bounds (w : σ → ℕ) (P Q : MvPolynomial σ R) (n m : ℕ)
    (hP : MvPolynomial.weightedTotalDegree w P ≤ n) (hQ : MvPolynomial.weightedTotalDegree w Q ≤ m) :
    MvPolynomial.weightedHomogeneousComponent w (n + m) (P * Q) =
      MvPolynomial.weightedHomogeneousComponent w n P * MvPolynomial.weightedHomogeneousComponent w m Q := by
  rw [← coeff_weightedLift, map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
    (by rwa [natDegree_weightedLift]) (by rwa [natDegree_weightedLift]),
    coeff_weightedLift, coeff_weightedLift]

theorem weightedComponent_prod_of_bounds {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (P : ι → MvPolynomial σ R) (n : ι → ℕ) (h : ∀ j ∈ s, MvPolynomial.weightedTotalDegree w (P j) ≤ n j) :
    MvPolynomial.weightedHomogeneousComponent w (∑ j ∈ s, n j) (∏ j ∈ s, P j) =
      ∏ j ∈ s, MvPolynomial.weightedHomogeneousComponent w (n j) (P j) := by
  rw [← coeff_weightedLift, map_prod, polynomial_coeff_prod_of_bounds]
  · simp only [coeff_weightedLift]
  · intro j hj
    rw [natDegree_weightedLift]
    exact h j hj

theorem weightedComponent_monomial (w : σ → ℕ) (d : σ →₀ ℕ) (r : R) (n : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w n (MvPolynomial.monomial d r) =
      if Finsupp.weight w d = n then MvPolynomial.monomial d r else 0 := by
  rw [← coeff_weightedLift, weightedLift_monomial, Polynomial.coeff_monomial]

theorem weightedComponent_X (w : σ → ℕ) (j : σ) (n : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w n (MvPolynomial.X j : MvPolynomial σ R) =
      if w j = n then MvPolynomial.X j else 0 := by
  rw [← coeff_weightedLift, weightedLift_X, Polynomial.coeff_monomial]

theorem weightedComponent_top_ne_zero (w : σ → ℕ) (P : MvPolynomial σ R) (hP : P ≠ 0) :
    MvPolynomial.weightedHomogeneousComponent w (MvPolynomial.weightedTotalDegree w P) P ≠ 0 := by
  rw [← coeff_weightedLift, ← natDegree_weightedLift R w P, Polynomial.coeff_natDegree]
  exact mt Polynomial.leadingCoeff_eq_zero.mp (mt (weightedLift_eq_zero_iff R w P).mp hP)

end LeanSF.PolynomialWeight
