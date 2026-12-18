module

public import SymmetricFunctions.IndependentPolynomialEvaluation
public import SymmetricFunctions.WeightedVariableScale

/-! Actual one-variable scaling and its finite sum act diagonally on genuine multivariate monomials. -/

@[expose] public section

namespace LeanSF.FiniteKernel

theorem variableRescale_coordinateHomogeneous {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (a : R) {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous (fun j => if j = i then 1 else 0) d) :
    variableRescale i a f = MvPolynomial.C (a ^ d) * f := by
  have h : Function.update (MvPolynomial.X : σ → MvPolynomial σ R) i
      (MvPolynomial.C a * MvPolynomial.X i) =
      (fun j => MvPolynomial.C (a ^ (if j = i then 1 else 0)) * MvPolynomial.X j) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, ite_true, pow_one]
    · simp only [Function.update_of_ne hj, hj, ite_false, pow_zero, map_one, one_mul]
  rw [variableRescale, h]
  exact aeval_weighted_scale hf a

theorem variableRescale_monomial {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (a c : R) (s : σ →₀ ℕ) :
    variableRescale i a (MvPolynomial.monomial s c) = a ^ s i • MvPolynomial.monomial s c := by
  have hw : Finsupp.weight (fun j => if j = i then 1 else 0) s = s i := by
    simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact fun h => h.symm
  rw [variableRescale_coordinateHomogeneous i a (MvPolynomial.isWeightedHomogeneous_monomial _ s c hw),
    Algebra.smul_def, MvPolynomial.algebraMap_eq]

noncomputable def summedVariableRescale (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (a : R) : Module.End R (MvPolynomial σ R) :=
  ∑ i : σ, (variableRescale i a).toLinearMap

theorem summedVariableRescale_apply (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (a : R) (f : MvPolynomial σ R) :
    summedVariableRescale R σ a f = ∑ i : σ, variableRescale i a f := by
  simp only [summedVariableRescale, LinearMap.sum_apply, AlgHom.toLinearMap_apply]

theorem summedVariableRescale_monomial (R : Type*) [CommSemiring R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (a c : R) (s : σ →₀ ℕ) :
    summedVariableRescale R σ a (MvPolynomial.monomial s c) =
      (∑ i : σ, a ^ s i) • MvPolynomial.monomial s c := by
  rw [summedVariableRescale_apply]
  simp_rw [variableRescale_monomial]
  exact Finset.sum_smul.symm

end LeanSF.FiniteKernel
