module

public import SymmetricFunctions.FiniteMacdonaldClearing
public import SymmetricFunctions.ClearedDifferenceActionDegree

/-! The actual finite D0 difference operator does not increase any natural weighted degree of its genuine polynomial representatives. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel PolynomialWeight

variable (σ : Type*) [Fintype σ] [DecidableEq σ]

theorem weightedDegree_finiteMacdonaldDifference_le (w : σ → ℕ) (i : Fin 2)
    (P Q : MvPolynomial σ RationalFunction)
    (h : finiteMacdonaldDifference σ i P = MvPolynomial.aeval (independentNode RationalFunction) Q) :
    MvPolynomial.weightedTotalDegree w Q ≤ MvPolynomial.weightedTotalDegree w P := by
  have hb := weightedDegree_clearedDifferenceAction_le RationalFunction w (Finset.univ : Finset σ)
    (parameter i) (parameter i.rev) P
  rw [← finiteMacdonaldDifference_cleared σ i P Q h] at hb
  rw [mul_comm (commonDifferenceDenominator Finset.univ
    (MvPolynomial.X : σ → MvPolynomial σ RationalFunction)) Q] at hb
  exact weightedTotalDegree_le_of_mul RationalFunction w
    (polynomial_commonDifferenceDenominator_ne_zero RationalFunction (Finset.univ : Finset σ)) hb

theorem weightedDegree_finiteMacdonaldMatrix_le (w : σ → ℕ) (i : Fin 2) {n : ℕ}
    (μ : Nat.Partition n) :
    MvPolynomial.weightedTotalDegree w
        (∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) *
          MvPolynomial.msymm σ RationalFunction ν) ≤
      MvPolynomial.weightedTotalDegree w (MvPolynomial.msymm σ RationalFunction μ) :=
  weightedDegree_finiteMacdonaldDifference_le σ w i _ _ (finiteMacdonaldDifference_msymm_polynomial σ i μ)

theorem weightedDegree_finiteMacdonaldHomogeneous_le (N n : ℕ) (hn : n ≤ N) (w : Fin N → ℕ)
    (i : Fin 2) (f : finiteHomogeneousSubmodule RationalFunction N n) :
    MvPolynomial.weightedTotalDegree w
        (finiteHomogeneousPolynomial RationalFunction N n (finiteMacdonaldHomogeneous N n hn i f)) ≤
      MvPolynomial.weightedTotalDegree w (finiteHomogeneousPolynomial RationalFunction N n f) :=
  weightedDegree_finiteMacdonaldDifference_le (Fin N) w i _ _
    (finiteMacdonaldHomogeneous_actual_difference N n hn i f)

end LeanSF.CoefficientField
