module

public import SymmetricFunctions.FiniteKernelPartialFractions
public import Mathlib.Tactic.LinearCombination

/-! The actual finite difference weights have the required constant quotient, without dividing by 1-b. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K ι : Type*} [Field K] [DecidableEq ι]

theorem differenceWeight_sum (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) :
    (1 - b) * (∑ i ∈ s, differenceWeight s u b i) = 1 - b ^ s.card := by
  let Q : K := ∏ j ∈ s, -u j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => neg_ne_zero.mpr (h0 j hj))
  have hP : (∏ j ∈ s, -(b * u j)) = b ^ s.card * Q := by
    simp only [Q, ← mul_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_eq_sum_ones]
  have hi (i : ι) (hi : i ∈ s) :
      ((1 - b) * u i * differenceWeight s u b i) * (∏ j ∈ s.erase i, -u j) =
        -((1 - b) * differenceWeight s u b i) * Q := by
    dsimp only [Q]
    rw [← Finset.mul_prod_erase s (fun j => -u j) hi]
    ring
  have h := congrArg (Polynomial.eval (0 : K)) (nodal_difference_partial_fractions s u b hu)
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Lagrange.eval_nodal, zero_sub] at h
  rw [hP] at h
  have hs : (∑ i ∈ s, ((1 - b) * u i * differenceWeight s u b i) *
      (∏ j ∈ s.erase i, -u j)) = -((1 - b) * ∑ i ∈ s, differenceWeight s u b i) * Q := by
    simp only [Finset.sum_congr rfl hi, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hs] at h
  change b ^ s.card * Q = Q + -((1 - b) * ∑ i ∈ s, differenceWeight s u b i) * Q at h
  have hz : ((1 - b) * (∑ i ∈ s, differenceWeight s u b i) - (1 - b ^ s.card)) * Q = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hQ)

end LeanSF.FiniteKernel
