module

public import SymmetricFunctions.PolynomialCoefficientContract
public import Mathlib.RingTheory.LaurentSeries

/-! Exact Laurent coefficients after replacing the variable of a polynomial by its inverse. -/

@[expose] public section

namespace LeanSF

noncomputable def polynomialAtInverse {R : Type*} [Semiring R]
    (P : Polynomial R) : LaurentSeries R :=
  P.sum (fun r a => HahnSeries.single (-(r : ℤ)) a)

@[simp] theorem polynomialAtInverse_monomial {R : Type*} [Semiring R]
    (r : ℕ) (a : R) :
    polynomialAtInverse (Polynomial.monomial r a) = HahnSeries.single (-(r : ℤ)) a := by
  change (Polynomial.monomial r a).sum (fun s b => HahnSeries.single (-(s : ℤ)) b) = _
  exact Polynomial.sum_monomial_index a _ (map_zero (HahnSeries.single (-(r : ℤ))))

theorem coeff_polynomialAtInverse_mul {R : Type*} [CommSemiring R]
    (P : Polynomial R) (S : LaurentSeries R) (k : ℤ) :
    (polynomialAtInverse P * S).coeff k =
      polynomialCoefficientContract R R (fun r => S.coeff (k + r)) P := by
  classical
  simp only [polynomialAtInverse, Polynomial.sum_def, Finset.sum_mul, HahnSeries.coeff_sum,
    HahnSeries.coeff_single_mul, sub_neg_eq_add, polynomialCoefficientContract_eq_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

end LeanSF
