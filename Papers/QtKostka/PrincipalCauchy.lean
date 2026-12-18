module

public import Papers.QtKostka.PrincipalEvaluation

/-!
# The Cauchy comparison at finite precision

The Schur expansion of the product of complete functions is the
coefficient of the Cauchy identity needed here. Specialize the other
alphabet to consecutive powers. The proof applies in each nilpotent
quotient and includes alphabet and block sizes equal to zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] {z : R} {r : ℕ} {α : Fin k → ℕ}

/-- The Cauchy identity after taking a specified monomial and specializing the second alphabet. -/
theorem principalCauchy (z : R) (b : ℕ) (hα : IsWeakComposition n α) :
    (∑ lam : Nat.Partition n, (kostkaCount lam α : R) *
        principalEval z b (schur R lam)) = ∏ i, blockSeries z (α i) b := by
  have h := congrArg (principalEval z b) (complete_prod_schur R hα)
  simpa only [map_prod, map_sum, map_smul, smul_eq_mul, principalEval_complete] using h.symm

/-- The coefficient of this Cauchy kernel, with all the block denominators cleared. -/
theorem principalCauchy_mul (hz : z^(r+1) = 0) (hb : r ≤ b) (hα : IsWeakComposition n α) :
    (∑ lam : Nat.Partition n, (kostkaCount lam α : R) *
      principalEval z b (schur R lam)) * (∏ i, qProduct z (α i)) = 1 := by
  rw [principalCauchy z b hα, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => blockSeries_stable hz hb _

/-- The degree series is the cleared Cauchy specialization, through every indicated order. -/
theorem principalCauchy_degree (hz : z^(r+1) = 0) (hb : r ≤ b)
    (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    degreeSeries μ α z =
      (∑ lam : Nat.Partition n, (kostkaCount lam α : R) *
        principalEval z b (schur R lam)) * qProduct z n := by
  have hu : IsUnit (∏ i, qProduct z (α i)) :=
    IsUnit.prod_univ_iff.mpr fun _ => isUnit_qProduct ⟨_,hz⟩ _
  apply hu.mul_right_cancel
  rw [degreeSeries_eq μ hα, admissibleSeries_mul hα, mul_right_comm,
    principalCauchy_mul hz hb hα, one_mul]

/-- Counting words by degree is equivalent to counting pairs by cocharge. -/
theorem degree_eq_cocharge_nil (hz : z^(r+1) = 0) (μ : Nat.Partition n)
    (hα : IsWeakComposition n α) :
    degreeSeries μ α z =
      ∑ lam : Nat.Partition n, (kostkaCount lam α : R) *
        ∑ x : SYT lam, z ^ cocharge x := by
  rw [principalCauchy_degree hz (Nat.le_add_right r n) μ hα, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro lam _
  rw [mul_assoc, principalEval_cocharge hz lam le_rfl]

end LeanSF.QtKostka
