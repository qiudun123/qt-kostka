module

public import Mathlib.Algebra.Polynomial.Laurent

/-! Positive powers of a genuine nonconstant Laurent monomial never equal one. -/

@[expose] public section

namespace LeanSF

theorem laurentT_pow_ne_one (R : Type*) [Semiring R] [Nontrivial R]
    (z : ℤ) (hz : z ≠ 0) (k : ℕ) (hk : 0 < k) :
    (LaurentPolynomial.T z : LaurentPolynomial R) ^ k ≠ 1 := by
  have he : (k : ℤ) * z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) hz
  intro h
  rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_zero] at h
  have hc := congrArg (fun p : LaurentPolynomial R => p.coeff 0) h
  simp only [LaurentPolynomial.T_apply, ite_eq_right he, ite_true, zero_ne_one] at hc

theorem one_sub_laurentT_pow_ne_zero (R : Type*) [Ring R] [Nontrivial R]
    (z : ℤ) (hz : z ≠ 0) (k : ℕ) (hk : 0 < k) :
    1 - (LaurentPolynomial.T z : LaurentPolynomial R) ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (laurentT_pow_ne_one R z hz k hk))

end LeanSF
