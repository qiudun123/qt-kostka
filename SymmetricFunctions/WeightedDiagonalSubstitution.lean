module

public import SymmetricFunctions.WeightedDegreeBounds
public import SymmetricFunctions.IndependentPolynomialEvaluation

/-! Diagonal variable substitutions commute with actual weight tracking and cannot increase any natural weighted degree. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

variable (R : Type*) [CommSemiring R] {σ : Type*}

noncomputable def diagonalSubstitution (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun j => MvPolynomial.C (a j) * MvPolynomial.X j)

@[simp] theorem diagonalSubstitution_X (a : σ → R) (j : σ) :
    diagonalSubstitution R a (MvPolynomial.X j) = MvPolynomial.C (a j) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

@[simp] theorem diagonalSubstitution_C (a : σ → R) (r : R) :
    diagonalSubstitution R a (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ _

theorem weightedLift_diagonalSubstitution (w : σ → ℕ) (a : σ → R) (P : MvPolynomial σ R) :
    weightedLift R w (diagonalSubstitution R a P) =
      Polynomial.map (diagonalSubstitution R a).toRingHom (weightedLift R w P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [diagonalSubstitution_C, weightedLift_C, Polynomial.map_C]
    exact congrArg Polynomial.C (diagonalSubstitution_C R a r).symm
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, hP, hQ]
  | mul_X P j hP =>
    simp only [map_mul, diagonalSubstitution_X, weightedLift_X, weightedLift_C,
      Polynomial.map_mul, Polynomial.map_monomial, Polynomial.C_mul_monomial, hP]
    rw [show (diagonalSubstitution R a).toRingHom (MvPolynomial.X j) =
      MvPolynomial.C (a j) * MvPolynomial.X j from diagonalSubstitution_X R a j]

theorem weightedTotalDegree_diagonalSubstitution_le (w : σ → ℕ) (a : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (diagonalSubstitution R a P) ≤
      MvPolynomial.weightedTotalDegree w P := by
  rw [← natDegree_weightedLift R w (diagonalSubstitution R a P), weightedLift_diagonalSubstitution,
    ← natDegree_weightedLift R w P]
  exact Polynomial.natDegree_map_le

theorem variableRescale_eq_diagonalSubstitution {K : Type*} [Field K] [DecidableEq σ] (j : σ) (a : K) :
    FiniteKernel.variableRescale j a = diagonalSubstitution K (Function.update (fun _ => 1) j a) := by
  ext k
  by_cases h : k = j
  · subst k
    simp only [FiniteKernel.variableRescale, MvPolynomial.aeval_X, Function.update_self,
      diagonalSubstitution_X]
  · simp only [FiniteKernel.variableRescale, MvPolynomial.aeval_X, Function.update_of_ne h,
      diagonalSubstitution_X, map_one, one_mul]

theorem weightedTotalDegree_variableRescale_le {K : Type*} [Field K] [DecidableEq σ]
    (w : σ → ℕ) (j : σ) (a : K) (P : MvPolynomial σ K) :
    MvPolynomial.weightedTotalDegree w (FiniteKernel.variableRescale j a P) ≤
      MvPolynomial.weightedTotalDegree w P := by
  rw [variableRescale_eq_diagonalSubstitution]
  exact weightedTotalDegree_diagonalSubstitution_le K w _ P

end LeanSF.PolynomialWeight
