module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Algebra.Operations

/-! Linear contraction of the coefficients of a polynomial against an arbitrary sequence. -/

@[expose] public section

namespace LeanSF

noncomputable def polynomialCoefficientContract (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) : Polynomial A →ₗ[R] A :=
  Polynomial.lsum (fun r => LinearMap.mulLeft R (c r))

theorem polynomialCoefficientContract_eq_sum (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) (P : Polynomial A) :
    polynomialCoefficientContract R A c P = ∑ r ∈ P.support, c r * P.coeff r := rfl

@[simp] theorem polynomialCoefficientContract_monomial (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) (r : ℕ) (a : A) :
    polynomialCoefficientContract R A c (Polynomial.monomial r a) = c r * a := by
  change (Polynomial.monomial r a).sum (fun r a => c r * a) = _
  exact Polynomial.sum_monomial_index a _ (mul_zero _)

theorem polynomialCoefficientContract_eq_sum_range (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) (P : Polynomial A) (N : ℕ)
    (hP : ∀ r, N < r → P.coeff r = 0) :
    polynomialCoefficientContract R A c P = ∑ r ∈ Finset.range (N + 1), c r * P.coeff r := by
  classical
  have hs : P.support ⊆ Finset.range (N + 1) := by
    intro r hr
    rw [Finset.mem_range]
    by_contra hn
    exact Polynomial.mem_support_iff.mp hr (hP r (by omega))
  change P.sum (fun r a => c r * a) = _
  exact Polynomial.sum_eq_of_subset _ (fun r => mul_zero (c r)) hs

@[simp] theorem polynomialCoefficientContract_C (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) (a : A) :
    polynomialCoefficientContract R A c (Polynomial.C a) = c 0 * a :=
  polynomialCoefficientContract_monomial R A c 0 a

@[simp] theorem polynomialCoefficientContract_one (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) :
    polynomialCoefficientContract R A c 1 = c 0 := by
  rw [← Polynomial.C_1, polynomialCoefficientContract_C, mul_one]

theorem polynomialCoefficientContract_mul_C (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) (P : Polynomial A) (a : A) :
    polynomialCoefficientContract R A c (P * Polynomial.C a) =
      polynomialCoefficientContract R A c P * a := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [add_mul, map_add, hP, hQ]
  | monomial r b =>
    rw [Polynomial.monomial_mul_C, polynomialCoefficientContract_monomial,
      polynomialCoefficientContract_monomial, mul_assoc]

theorem polynomialCoefficientContract_mul_X_pow (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (c : ℕ → A) (P : Polynomial A) (j : ℕ) :
    polynomialCoefficientContract R A c (P * Polynomial.X ^ j) =
      polynomialCoefficientContract R A (fun r => c (r + j)) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [add_mul, map_add, hP, hQ]
  | monomial r b =>
    rw [Polynomial.monomial_mul_X_pow, polynomialCoefficientContract_monomial,
      polynomialCoefficientContract_monomial]

end LeanSF
