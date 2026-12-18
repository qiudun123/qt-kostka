module

public import Papers.QtKostka.SequenceLevels
public import Papers.QtKostka.SequenceSeries
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Removing the height bound in the power series ring

Work modulo each positive power of the series variable and compare
the coefficient immediately below that power. The denominator is a unit
in the original ring since its constant coefficient is one.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- The ideal discarding exactly the terms of degree greater than r. -/
noncomputable def orderIdeal (r : ℕ) : Ideal (PowerSeries ℚ) :=
  Ideal.span {(X : PowerSeries ℚ) ^ (r+1)}

/-- The variable in the quotient satisfies the expected nilpotence relation. -/
theorem orderIdeal_pow (r : ℕ) :
    (Ideal.Quotient.mk (orderIdeal r) X)^(r+1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- An equality modulo degree r+1 implies equality of the coefficients at r. -/
theorem coeff_of_orderIdeal {p q : PowerSeries ℚ}
    (h : Ideal.Quotient.mk (orderIdeal r) p = Ideal.Quotient.mk (orderIdeal r) q) :
    coeff r p = coeff r q := by
  have hd : (X : PowerSeries ℚ)^(r+1) ∣ p - q := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact h
  have he := (PowerSeries.X_pow_dvd_iff.mp hd) r (Nat.lt_succ_self r)
  rwa [map_sub, sub_eq_zero] at he

/-- All factors of the denominator have constant term one. -/
theorem constant_qProduct (n : ℕ) : constantCoeff (qProduct (X : PowerSeries ℚ) n) = 1 := by
  simp [qProduct]

/-- Equality at every order gives the exact quotient formula for the unbounded sum. -/
theorem sequenceSeries_formula (n : ℕ) (A : Finset (Fin (n-1))) :
    sequenceSeries n A = X ^ descentWeight (n := n) A * (qProduct X n)⁻¹ := by
  apply PowerSeries.ext
  intro d
  rw [coeff_sequenceSeries n A (Nat.le_add_right d A.card)]
  apply coeff_of_orderIdeal
  let f := Ideal.Quotient.mk (orderIdeal d)
  have he : f (cutSeries X n A (d + A.card) * qProduct X n) =
      f (X ^ descentWeight (n := n) A) := by
    simp only [cutSeries, qProduct, map_mul, map_prod, map_one, map_sub, map_sum, map_pow]
    exact cutSeries_stable (orderIdeal_pow d) n A le_rfl
  rw [map_mul (Ideal.Quotient.mk (orderIdeal d)) (X ^ _), ← he, ← map_mul,
    mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [constant_qProduct]; exact one_ne_zero), mul_one]

/-- The cleared form used in the tableau comparison. -/
theorem sequenceSeries_mul (n : ℕ) (A : Finset (Fin (n-1))) :
    sequenceSeries n A * qProduct X n = X ^ descentWeight (n := n) A := by
  rw [sequenceSeries_formula, mul_assoc, PowerSeries.inv_mul_cancel _
    (by rw [constant_qProduct]; exact one_ne_zero), mul_one]

end LeanSF.QtKostka
