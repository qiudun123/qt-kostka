module

public import SymmetricFunctions.RankClearedDifferenceAction
public import SymmetricFunctions.DiagramSpectralRows

/-! Actual all-partition diagonal coefficients of original D0, with the q-oriented candidate spectrum genuinely identified and separated. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel PolynomialWeight

theorem macdonaldDParameterMatrix_diagonal_row (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    macdonaldDParameterMatrix i 0 n μ μ =
      (parameter i.rev) ^ partitionLength μ + (1 - parameter i.rev) *
        ∑ j : Fin (partitionLength μ), (parameter i.rev) ^ j.val * (parameter i) ^ partitionRow μ j := by
  let N := partitionLength μ
  let w := rankWeight N
  let e := partitionRowExponent μ
  let m := Finsupp.weight w e
  let D : MvPolynomial (Fin N) RationalFunction := commonDifferenceDenominator Finset.univ MvPolynomial.X
  let d := MvPolynomial.weightedTotalDegree w D
  let H := MvPolynomial.weightedHomogeneousComponent w d D
  let T : MvPolynomial (Fin N) RationalFunction := MvPolynomial.monomial e 1
  let P := MvPolynomial.msymm (Fin N) RationalFunction μ
  let Q : MvPolynomial (Fin N) RationalFunction := ∑ ν : Nat.Partition n,
    MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) * MvPolynomial.msymm (Fin N) RationalFunction ν
  let c := (parameter i.rev) ^ N + (1 - parameter i.rev) *
    ∑ j : Fin N, (parameter i.rev) ^ j.val * (parameter i) ^ partitionRow μ j
  have hQ : MvPolynomial.weightedTotalDegree w Q ≤ m := macdonaldMatrix_rankDegree_le i n μ
  have hQt : MvPolynomial.weightedHomogeneousComponent w m Q =
      MvPolynomial.monomial e (macdonaldDParameterMatrix i 0 n μ μ) := macdonaldMatrix_rankComponent i n μ
  have hH : H ≠ 0 := weightedComponent_top_ne_zero RationalFunction w D
    (polynomial_commonDifferenceDenominator_ne_zero RationalFunction Finset.univ)
  have hT : T ≠ 0 := fun hz => one_ne_zero (MvPolynomial.monomial_eq_zero.mp hz)
  have hc := finiteMacdonaldDifference_matrix_cleared (Fin N) i μ
  change D * Q = clearedDifferenceAction RationalFunction Finset.univ (parameter i) (parameter i.rev) P at hc
  have ht := congrArg (MvPolynomial.weightedHomogeneousComponent w (d + m)) hc
  rw [weightedComponent_mul_of_bounds RationalFunction w D Q d m le_rfl hQ, hQt] at ht
  have ha : MvPolynomial.weightedHomogeneousComponent w (d + m)
      (clearedDifferenceAction RationalFunction Finset.univ (parameter i) (parameter i.rev) P) =
      (H * T) * MvPolynomial.C c := rankComponent_clearedDifferenceAction RationalFunction μ (parameter i) (parameter i.rev)
  rw [ha] at ht
  have hm : MvPolynomial.monomial e (macdonaldDParameterMatrix i 0 n μ μ) =
      MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ μ) * T := by
    change _ = MvPolynomial.C _ * MvPolynomial.monomial e 1
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hm] at ht
  change macdonaldDParameterMatrix i 0 n μ μ = c
  apply MvPolynomial.C_injective
  apply mul_left_cancel₀ (mul_ne_zero hH hT)
  calc
    (H * T) * MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ μ) =
        H * (MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ μ) * T) := by ring
    _ = (H * T) * MvPolynomial.C c := ht

theorem macdonaldDParameterMatrix_zero_diagonal (n : ℕ) (μ : Nat.Partition n) :
    macdonaldDParameterMatrix (0 : Fin 2) 0 n μ μ = partitionCandidateEigenvalue μ := by
  rw [macdonaldDParameterMatrix_diagonal_row,
    partitionCandidateEigenvalue_eq_sum_rows μ (partitionLength μ) le_rfl]
  change t ^ partitionLength μ + (1 - t) *
      ∑ j : Fin (partitionLength μ), t ^ j.val * q ^ partitionPaddedRow μ j.val = _
  rw [Fin.sum_univ_eq_sum_range (fun j => t ^ j * q ^ partitionPaddedRow μ j) (partitionLength μ)]

theorem macdonaldDParameterMatrix_zero_diagonal_injective (n : ℕ) :
    Function.Injective (fun μ : Nat.Partition n => macdonaldDParameterMatrix (0 : Fin 2) 0 n μ μ) := by
  intro μ ν h
  apply partitionCandidateEigenvalue_injective n
  exact (macdonaldDParameterMatrix_zero_diagonal n μ).symm.trans
    (h.trans (macdonaldDParameterMatrix_zero_diagonal n ν))

end LeanSF.CoefficientField
