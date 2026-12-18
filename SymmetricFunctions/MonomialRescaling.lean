module

public import SymmetricFunctions.WeightedDiagonalSubstitution
public import SymmetricFunctions.MacdonaldRankComponent

/-! Actual diagonal substitutions preserve monomial exponents, with exact scalar powers; this identifies the shifted highest partition component. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

theorem diagonalSubstitution_monomial (R : Type*) [CommSemiring R] {σ : Type*}
    (a : σ → R) (d : σ →₀ ℕ) (r : R) :
    diagonalSubstitution R a (MvPolynomial.monomial d r) =
      MvPolynomial.monomial d (r * d.prod (fun j n => a j ^ n)) := by
  classical
  rw [diagonalSubstitution, MvPolynomial.aeval_monomial]
  change MvPolynomial.C r * d.prod (fun j n => (MvPolynomial.C (a j) * MvPolynomial.X j) ^ n) = _
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [← mul_assoc, ← map_mul]
  exact MvPolynomial.monomial_eq.symm

theorem finsupp_prod_update_one_pow {A σ : Type*} [CommMonoid A] [DecidableEq σ]
    (d : σ →₀ ℕ) (i : σ) (a : A) :
    d.prod (fun j n => (Function.update (fun _ : σ => (1 : A)) i a j) ^ n) = a ^ d i := by
  rw [Finsupp.prod, Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ hji
    rw [Function.update_of_ne hji, one_pow]
  · intro hi
    have hd : d i = 0 := by
      by_contra h
      exact hi (Finsupp.mem_support_iff.mpr h)
    rw [Function.update_self, hd, pow_zero]

theorem variableRescale_monomial {K σ : Type*} [Field K] [DecidableEq σ]
    (i : σ) (a : K) (d : σ →₀ ℕ) (r : K) :
    FiniteKernel.variableRescale i a (MvPolynomial.monomial d r) =
      MvPolynomial.monomial d (r * a ^ d i) := by
  rw [variableRescale_eq_diagonalSubstitution, diagonalSubstitution_monomial, finsupp_prod_update_one_pow]

theorem weightedComponent_diagonalSubstitution (R : Type*) [CommSemiring R] {σ : Type*}
    (w : σ → ℕ) (n : ℕ) (a : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.weightedHomogeneousComponent w n (diagonalSubstitution R a P) =
      diagonalSubstitution R a (MvPolynomial.weightedHomogeneousComponent w n P) := by
  rw [← coeff_weightedLift, weightedLift_diagonalSubstitution, Polynomial.coeff_map, coeff_weightedLift]
  rfl

theorem weightedComponent_variableRescale {K σ : Type*} [Field K] [DecidableEq σ]
    (w : σ → ℕ) (n : ℕ) (i : σ) (a : K) (P : MvPolynomial σ K) :
    MvPolynomial.weightedHomogeneousComponent w n (FiniteKernel.variableRescale i a P) =
      FiniteKernel.variableRescale i a (MvPolynomial.weightedHomogeneousComponent w n P) := by
  simp only [variableRescale_eq_diagonalSubstitution, weightedComponent_diagonalSubstitution]

theorem msymm_rescale_rankComponent (K : Type*) [Field K] {n : ℕ} (μ : Nat.Partition n)
    (i : Fin (partitionLength μ)) (a : K) :
    MvPolynomial.weightedHomogeneousComponent (rankWeight (partitionLength μ))
        (Finsupp.weight (rankWeight (partitionLength μ)) (partitionRowExponent μ))
          (FiniteKernel.variableRescale i a (MvPolynomial.msymm (Fin (partitionLength μ)) K μ)) =
      MvPolynomial.monomial (partitionRowExponent μ) (a ^ partitionRow μ i) := by
  rw [weightedComponent_variableRescale, msymm_rankComponent, variableRescale_monomial, one_mul,
    partitionRowExponent_apply]

end LeanSF.PolynomialWeight
