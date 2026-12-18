module

public import Papers.QtKostka.SeriesProduct

/-!
# The complete-function kernel as a bivariate product

Use a second formal variable for the homogeneous degree.
Multiplying by the last linear denominator recovers the
rectangular recurrence for its coefficients.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ} {R : Type*} [CommRing R]

/-- Geometric series in the outer variable with the indicated ratio. -/
noncomputable def geometricSeries (a : R) : PowerSeries R :=
  PowerSeries.mk fun j => a ^ j

/-- Each factor is the reciprocal of the corresponding linear polynomial. -/
theorem geometricSeries_mul (a : R) :
    geometricSeries a * (1 - C a * X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  apply PowerSeries.ext
  intro j
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, geometricSeries]
  | succ j => rw [map_sub, coeff_succ_mul_X, coeff_mul_C, geometricSeries, coeff_mk,
      coeff_mk, pow_succ, sub_self, coeff_one, ite_eq_right (Nat.succ_ne_zero _)]

/-- Product of reciprocals for the letters with exponents zero through b. -/
noncomputable def rowKernel (z : R) (b : ℕ) : PowerSeries R :=
  ∏ j ∈ Finset.range (b+1), geometricSeries (z^j)

/-- Clear just the last linear factor. -/
theorem rowKernel_step (z : R) (b : ℕ) :
    rowKernel z (b+1) * (1 - C (z^(b+1)) * X) = rowKernel z b := by
  rw [rowKernel, Finset.prod_range_succ, mul_assoc, geometricSeries_mul, mul_one]
  rfl

/-- The coefficient of the product is the bounded weak-sequence sum. -/
theorem coeff_rowKernel (z : R) (m b : ℕ) :
    coeff m (rowKernel z b) = blockSeries z m b := by
  induction b generalizing m with
  | zero =>
    simp [rowKernel, geometricSeries, blockSeries_boundary z m 0 (Or.inr rfl)]
  | succ b ih =>
    induction m with
    | zero =>
      rw [blockSeries_boundary z _ _ (.inl rfl), coeff_zero_eq_constantCoeff_apply]
      simp [rowKernel, geometricSeries]
    | succ m hm =>
      have he := congrArg (coeff (m+1)) (rowKernel_step z b)
      rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C,
        hm, ih] at he
      rw [blockSeries_step]
      exact sub_eq_iff_eq_add.mp he

/-- The infinite product in the sense of its stabilized bivariate coefficients.
Only the factors up to exponent r enter the answer at order r. -/
theorem rowKernel_stable (m : ℕ) (hb : r ≤ b) :
    coeff r (coeff m (rowKernel (X : PowerSeries ℚ) b)) =
      coeff r (qProduct (X : PowerSeries ℚ) m)⁻¹ := by
  rw [coeff_rowKernel, coeff_blockSeries m hb]

end LeanSF.QtKostka
