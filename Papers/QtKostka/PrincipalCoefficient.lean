module

public import Papers.QtKostka.StableSeries

/-!
# Each intermediate coefficient of the principal Cauchy identity

Take the coefficient of the prescribed monomial before specializing
the second alphabet. The coefficient of degree r uses precisely a
finite product with exponents through r or any larger cutoff.
-/

@[expose] public section

namespace LeanSF.QtKostka

open PowerSeries SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k b r : ℕ} {α : Fin k → ℕ}

/-- The coefficient of a monomial in the Schur sum of the specified size. -/
noncomputable def principalCoefficient (n : ℕ) (α : Fin k → ℕ) : PowerSeries ℚ :=
  ∑ lam : Nat.Partition n,
    (specialize (PowerSeries ℚ) k (schur (PowerSeries ℚ) lam)).val.coeff (alphabetExponent α) *
      principalSeries lam

/-- No other size contributes to the coefficient. -/
theorem principalCoefficient_wrong {m : ℕ} (hα : IsWeakComposition n α) (hne : m ≠ n) :
    principalCoefficient m α = 0 := by
  have he : ¬ IsWeakComposition m α := fun h => hne (h.symm.trans hα)
  simp only [principalCoefficient,schur_coefficient_all,kostkaCount_wrong_total _ he,
    Nat.cast_zero, zero_mul, Finset.sum_const_zero]

/-- At the correct size, the product of row reciprocals gives the exact coefficient. -/
theorem principalCoefficient_rows (hα : IsWeakComposition n α) :
    principalCoefficient n α = ∏ i, (qProduct (X : PowerSeries ℚ) (α i))⁻¹ := by
  simp only [principalCoefficient,schur_coefficient_all]
  exact cauchySeries_product hα

/-- Any larger cutoff of the row products gives exactly the same coefficient at order r. -/
theorem principalCoefficient_finite (hα : IsWeakComposition n α) (hb : r ≤ b) :
    coeff r (principalCoefficient n α) =
      coeff r (∏ i, coeff (α i) (rowKernel (X : PowerSeries ℚ) b)) := by
  rw [principalCoefficient_rows hα, coeff_rowKernels hα hb]

/-- The denominator is a unit and its inverse is the product of the inverses. -/
theorem principalCoefficient_reciprocal (hα : IsWeakComposition n α) :
    IsUnit (∏ i, qProduct (X : PowerSeries ℚ) (α i)) ∧
    principalCoefficient n α = (∏ i, qProduct (X : PowerSeries ℚ) (α i))⁻¹ := by
  have hc : constantCoeff (∏ i, qProduct (X : PowerSeries ℚ) (α i)) = 1 := by
    simp [map_prod,constant_qProduct]
  have hu : IsUnit (∏ i, qProduct (X : PowerSeries ℚ) (α i)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  refine ⟨hu, hu.mul_right_cancel ?_⟩
  rw [PowerSeries.inv_mul_cancel _ (by rw [hc]; exact one_ne_zero),
    principalCoefficient_rows hα, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ =>
    PowerSeries.inv_mul_cancel _ (by rw [constant_qProduct]; exact one_ne_zero)

/-- The last equality before the homogeneous comparison, without clearing denominators. -/
theorem principalCoefficient_degree (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    principalCoefficient n α = (qProduct X n)⁻¹ * degreeSeries μ α (X : PowerSeries ℚ) := by
  rw [cauchySeries_degree μ hα, mul_comm _ (qProduct _ _), ← mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [constant_qProduct]; exact one_ne_zero), one_mul]
  simp only [principalCoefficient,schur_coefficient_all]


end LeanSF.QtKostka
