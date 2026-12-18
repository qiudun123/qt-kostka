module

public import SymmetricFunctions.PolynomialCoefficientContract

/-! Finite coefficient contraction of a polynomial product, with no infinite rearrangement. -/

@[expose] public section

namespace LeanSF

theorem polynomialCoefficientContract_mul (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] (c : ℕ → A) (P Q : Polynomial A) :
    polynomialCoefficientContract R A c (P * Q) =
      polynomialCoefficientContract R A
        (fun r => polynomialCoefficientContract R A (fun j => c (j + r)) Q) P := by
  induction P using Polynomial.induction_on' with
  | add P S hP hS => simp only [add_mul, map_add, hP, hS]
  | monomial r a =>
    have hp : Polynomial.monomial r a * Q = (Q * Polynomial.X ^ r) * Polynomial.C a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      ac_rfl
    rw [hp, polynomialCoefficientContract_mul_C, polynomialCoefficientContract_mul_X_pow,
      polynomialCoefficientContract_monomial]

end LeanSF
