module

public import Papers.QtKostka.UnboundedSeries

/-!
# The product form of the sequence series

The positive steps supply the numerator one by one.
Each unrestricted geometric factor is the inverse of a unit.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- The individual denominator factors are inverted as formal series. -/
theorem inverse_qProduct (n : ℕ) :
    (qProduct (X : PowerSeries ℚ) n)⁻¹ =
      ∏ i ∈ Finset.range n, (1 - X ^ (i+1))⁻¹ := by
  have hu : IsUnit (qProduct (X : PowerSeries ℚ) n) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constant_qProduct]
    exact isUnit_one
  apply hu.mul_right_cancel
  rw [PowerSeries.inv_mul_cancel _ (by rw [constant_qProduct]; exact one_ne_zero),
    qProduct, ← Finset.prod_mul_distrib]
  symm
  apply Finset.prod_eq_one
  intro i _
  exact PowerSeries.inv_mul_cancel _ (by simp)

/-- The cut sequence expansion, with products over the prescribed steps and all parts. -/
theorem sequenceSeries_product (n : ℕ) (A : Finset (Fin (n-1))) :
    sequenceSeries n A = (∏ i ∈ A, X ^ (n - (i.val+1))) *
      ∏ i ∈ Finset.range n, (1 - X ^ (i+1))⁻¹ := by
  rw [sequenceSeries_formula, inverse_qProduct, Finset.prod_pow_eq_pow_sum, descentWeight]

/-- No strict rises are required for the complete function of any degree. -/
theorem cutSeries_empty {R : Type*} [CommRing R] (z : R) (n b : ℕ) :
    cutSeries z n ∅ b = blockSeries z n b := by
  rw [cutSeries_eq z n (show (∅ : Finset (Fin (n-1))).card ≤ b by simp)]
  simp [descentWeight]

/-- Every coefficient of the reciprocal is obtained from the corresponding rectangle.
The height requirement has no extra dependence on its width. -/
theorem coeff_blockSeries (n : ℕ) (hb : r ≤ b) :
    coeff r (blockSeries X n b : PowerSeries ℚ) = coeff r (qProduct (X : PowerSeries ℚ) n)⁻¹ := by
  have h := coeff_sequenceSeries n ∅ hb
  rw [cutSeries_empty, sequenceSeries_formula] at h
  simpa [descentWeight] using h.symm

end LeanSF.QtKostka
