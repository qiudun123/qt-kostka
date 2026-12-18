module

public import Papers.QtKostka.PrincipalSeries

/-!
# Cauchy coefficients in the infinite alphabet

At each monomial the product kernel factors into complete rows.
The coefficient of a given power uses only finitely many factors,
even when a part of the prescribed content is zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ} {α : Fin k → ℕ}

/-- The degree series is the cleared coefficient of the infinite Cauchy kernel. -/
theorem cauchySeries_degree (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    degreeSeries μ α (X : PowerSeries ℚ) =
      (∑ lam : Nat.Partition n, (kostkaCount lam α : PowerSeries ℚ) * principalSeries lam) *
        qProduct X n := by
  rw [Finset.sum_mul]
  have he (lam : Nat.Partition n) : principalSeries lam * qProduct X n =
      ∑ x : SYT lam, X ^ cocharge x := (mul_comm _ _).trans (principalSeries_cocharge lam)
  simp only [mul_assoc, he]
  apply PowerSeries.ext
  intro d
  apply coeff_of_orderIdeal
  simp only [degreeSeries, map_sum, map_mul, map_natCast, map_pow]
  exact degree_eq_cocharge_nil (orderIdeal_pow d) μ hα

/-- The coefficient indexed by any weak composition is the product of the row reciprocals. -/
theorem cauchySeries_product (hα : IsWeakComposition n α) :
    (∑ lam : Nat.Partition n, (kostkaCount lam α : PowerSeries ℚ) * principalSeries lam) =
      ∏ i, (qProduct (X : PowerSeries ℚ) (α i))⁻¹ := by
  have hu (m : ℕ) : IsUnit (qProduct (X : PowerSeries ℚ) m) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constant_qProduct]
    exact isUnit_one
  have hv : IsUnit (∏ i, qProduct (X : PowerSeries ℚ) (α i)) :=
    IsUnit.prod_univ_iff.mpr fun i => hu _
  apply (hu n).mul_right_cancel
  apply hv.mul_right_cancel
  rw [← cauchySeries_degree (Nat.Partition.indiscrete n) hα, degreeSeries_eq _ hα,
    admissibleSeries_mul hα, mul_right_comm, ← Finset.prod_mul_distrib]
  symm
  have h (i : Fin k) : (qProduct (X : PowerSeries ℚ) (α i))⁻¹ * qProduct X (α i) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constant_qProduct]; exact one_ne_zero)
  rw [Finset.prod_eq_one (fun i _ => h i), one_mul]

/-- The finite product of all rows gives the correct infinite coefficient
as soon as the second alphabet includes exponents through r. -/
theorem coeff_rowKernels (hα : IsWeakComposition n α) (hb : r ≤ b) :
    coeff r (∏ i, coeff (α i) (rowKernel (X : PowerSeries ℚ) b)) =
      coeff r (∏ i, (qProduct (X : PowerSeries ℚ) (α i))⁻¹) := by
  simp only [coeff_rowKernel]
  rw [← principalCauchy X b hα, ← cauchySeries_product hα, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [coeff_natCast_mul, coeff_natCast_mul, coeff_principalSeries lam hb]

end LeanSF.QtKostka
