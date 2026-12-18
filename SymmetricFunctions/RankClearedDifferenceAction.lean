module

public import SymmetricFunctions.DifferenceWeightTopComponent
public import SymmetricFunctions.MonomialRescaling
public import SymmetricFunctions.ClearedDifferenceActionDegree

/-! The actual cleared finite difference action has the exact row scalar at its highest rank-weight component. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open PolynomialWeight

theorem rankComponent_clearedDifferenceAction (K : Type*) [Field K] {n : ℕ}
    (μ : Nat.Partition n) (a b : K) :
    MvPolynomial.weightedHomogeneousComponent (rankWeight (partitionLength μ))
        (MvPolynomial.weightedTotalDegree (rankWeight (partitionLength μ))
          (commonDifferenceDenominator Finset.univ
            (MvPolynomial.X : Fin (partitionLength μ) → MvPolynomial (Fin (partitionLength μ)) K)) +
          Finsupp.weight (rankWeight (partitionLength μ)) (partitionRowExponent μ))
        (clearedDifferenceAction K Finset.univ a b (MvPolynomial.msymm (Fin (partitionLength μ)) K μ)) =
      (MvPolynomial.weightedHomogeneousComponent (rankWeight (partitionLength μ))
        (MvPolynomial.weightedTotalDegree (rankWeight (partitionLength μ))
          (commonDifferenceDenominator Finset.univ
            (MvPolynomial.X : Fin (partitionLength μ) → MvPolynomial (Fin (partitionLength μ)) K)))
        (commonDifferenceDenominator Finset.univ MvPolynomial.X) *
        MvPolynomial.monomial (partitionRowExponent μ) 1) *
        MvPolynomial.C (b ^ partitionLength μ + (1 - b) *
          ∑ j : Fin (partitionLength μ), b ^ j.val * a ^ partitionRow μ j) := by
  let N := partitionLength μ
  let w := rankWeight N
  let e := partitionRowExponent μ
  let m := Finsupp.weight w e
  let D : MvPolynomial (Fin N) K := commonDifferenceDenominator Finset.univ MvPolynomial.X
  let d := MvPolynomial.weightedTotalDegree w D
  let H := MvPolynomial.weightedHomogeneousComponent w d D
  let T : MvPolynomial (Fin N) K := MvPolynomial.monomial e 1
  let P := MvPolynomial.msymm (Fin N) K μ
  have hP : MvPolynomial.weightedTotalDegree w P ≤ m := msymm_rankDegree_le K μ
  have hPt : MvPolynomial.weightedHomogeneousComponent w m P = T := msymm_rankComponent K μ
  have hWt (j : Fin N) : MvPolynomial.weightedHomogeneousComponent w d
      (clearedDifferenceWeight Finset.univ MvPolynomial.X (MvPolynomial.C b) j) =
      MvPolynomial.C (b ^ j.val) * H := rankComponent_clearedDifferenceWeight K N j b
  have hUt (j : Fin N) : MvPolynomial.weightedHomogeneousComponent w m (variableRescale j a P) =
      MvPolynomial.monomial e (a ^ partitionRow μ j) := msymm_rescale_rankComponent K μ j a
  have hshift (j : Fin N) : MvPolynomial.weightedHomogeneousComponent w (d + m)
      (clearedDifferenceWeight Finset.univ MvPolynomial.X (MvPolynomial.C b) j * variableRescale j a P) =
      (MvPolynomial.C (b ^ j.val) * H) * MvPolynomial.monomial e (a ^ partitionRow μ j) := by
    rw [weightedComponent_mul_of_bounds K w _ _ d m
      (weightedDegree_clearedDifferenceWeight_le K w Finset.univ b j (Finset.mem_univ j))
      ((weightedTotalDegree_variableRescale_le w j a P).trans hP), hWt, hUt]
  change MvPolynomial.weightedHomogeneousComponent w (d + m)
      (clearedDifferenceAction K Finset.univ a b P) =
    (H * T) * MvPolynomial.C (b ^ N + (1 - b) * ∑ j : Fin N, b ^ j.val * a ^ partitionRow μ j)
  rw [clearedDifferenceAction]
  simp only [map_add, map_sum, MvPolynomial.weightedHomogeneousComponent_C_mul,
    Finset.card_univ, Fintype.card_fin]
  rw [weightedComponent_mul_of_bounds K w D P d m le_rfl hP, hPt]
  simp only [hshift]
  simp only [T, MvPolynomial.monomial_eq, map_one, one_mul, map_mul, map_sum,
    mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

end LeanSF.FiniteKernel
