module

public import Papers.QtKostka.StaircaseWords

/-!
# Jacobi-Trudi extraction on exact fibers

Use the determinant with rows permuted. Hence the staircase stays
attached to the letters and the permutation acts on the target exponent.
This avoids changing the labels of any filling.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k}

/-- Jacobi-Trudi expanded with the row permutation, including the empty determinant. -/
theorem schur_permuted_rows (lam : Nat.Partition n) (k : ℕ) (hk : partitionLength lam ≤ k) :
    schur ℚ lam =
      ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℚ) •
        ∏ j, completeInt ℚ ((partitionAlternantExponent lam k (σ j) : ℤ) - (j.rev.val : ℤ))) := by
  rw [← det_jacobiTrudiMatrixAt ℚ lam k hk, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [jacobiTrudiMatrixAt,partitionAlternantExponent_sub_rev]
  change (((Equiv.Perm.sign σ : ℤ) : SymmetricFunction ℚ) * _) = _
  rw [Algebra.smul_def]
  congr 1

/-- A complete-product pairing reads the shifted content of each word. -/
theorem hall_refined_shifted (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) (r : Fin k → ℕ) :
    hallForm ℚ (∏ j, completeInt ℚ ((r j : ℤ) - (j.rev.val : ℤ)))
      (refinedFunction ℚ μ D d).val =
      ∑ u ∈ refinedWords μ D d k, if shiftedCounts u = r then (1 : ℚ) else 0 := by
  rw [hallForm_completeInt_finprod ℚ r (fun j => j.rev.val),specialize_refinedFunction,
    refinedPolynomial,Finset.sum_mul,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [prod_X_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul,shiftedCounts_exponent,
    MvPolynomial.coeff_monomial]
  simp only [alphabetExponent_injective.eq_iff]

/-- Signed word sum on the actual degree and descent fiber for any sufficient alphabet. -/
theorem exactOdd_card_signed (lam μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ)
    (hk : partitionLength lam ≤ k) :
    ((exactOdd lam μ d D).card : ℚ) =
      ∑ u ∈ refinedWords μ D d k, staircaseSign (partitionAlternantExponent lam k) u := by
  rw [← refinedFunction_repr_odd,← hallForm_schur_eq_schurCoeff,
    schur_permuted_rows lam k hk,map_sum,LinearMap.sum_apply]
  simp only [staircaseSign,map_smul,LinearMap.smul_apply]
  rw [Finset.sum_comm (s := refinedWords μ D d k)]
  apply Finset.sum_congr rfl
  intro σ _
  have hs := hall_refined_shifted μ D d (partitionAlternantExponent lam k ∘ σ)
  simp only [Function.comp_apply] at hs
  rw [hs,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [smul_eq_mul]

end LeanSF.QtKostka
