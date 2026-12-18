module

public import SymmetricFunctions.NodeDifferenceOperator

/-! Actual finite Schur functions are eigenfunctions of reciprocal-parameter finite difference operators; the cleared identity holds over every integral domain. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open SymmetricFunction

theorem nodeDifferenceOperator_finiteSchur (R S : Type*) [CommRing R] [Field S] [Algebra R S]
    {n N : ℕ} (μ : Nat.Partition n) (hN : partitionLength μ ≤ N)
    (u : Fin N → S) (hu : Function.Injective u) (a b : R) (hab : a * b = 1) :
    nodeDifferenceOperator R S (Fin N) u a b (finiteSchur R N μ) =
      ((algebraMap R S b) ^ N + (1 - algebraMap R S b) * (algebraMap R S b) ^ (N - 1) *
        ∑ j : Fin N, (algebraMap R S a) ^ partitionAlternantExponent μ N j) *
      MvPolynomial.aeval u (finiteSchur R N μ) := by
  have hP : summedVariableRescale R (Fin N) a (finiteSchur R N μ * staircaseAlternant R N) =
      (∑ j : Fin N, a ^ partitionAlternantExponent μ N j) •
        (finiteSchur R N μ * staircaseAlternant R N) := by
    rw [finiteSchur_mul_staircaseAlternant R μ N hN]
    exact summedVariableRescale_schurAlternant R μ N a
  simpa only [map_sum, map_pow] using nodeDifferenceOperator_eigen_of_product R S u hu a b hab
    (finiteSchur R N μ) (∑ j : Fin N, a ^ partitionAlternantExponent μ N j) hP

theorem clearedDifferenceAction_finiteSchur (R : Type*) [CommRing R] [IsDomain R]
    {n N : ℕ} (μ : Nat.Partition n) (hN : partitionLength μ ≤ N) (a b : R) (hab : a * b = 1) :
    clearedDifferenceAction R Finset.univ a b (finiteSchur R N μ) =
      MvPolynomial.C (b ^ N + (1 - b) * b ^ (N - 1) *
        ∑ j : Fin N, a ^ partitionAlternantExponent μ N j) *
      (commonDifferenceDenominator Finset.univ (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) *
        finiteSchur R N μ) := by
  apply independentNode_aeval_injective (K := R)
  rw [aeval_clearedDifferenceAction_nodes R (FractionRing (MvPolynomial (Fin N) R)) (Fin N)
      (independentNode R) independentNode_injective a b,
    nodeDifferenceOperator_finiteSchur R (FractionRing (MvPolynomial (Fin N) R)) μ hN
      (independentNode R) independentNode_injective a b hab]
  simp only [map_mul, MvPolynomial.aeval_C, map_add, map_pow, map_sub, map_one, map_sum,
    aeval_commonDifferenceDenominator]
  ring

end LeanSF.FiniteKernel
