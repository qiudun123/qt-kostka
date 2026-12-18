module

public import SymmetricFunctions.InversePolynomialSeries
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The existing finite polynomial-at-inverse sum is an actual algebra homomorphism. -/

@[expose] public section

namespace LeanSF

theorem algebraMap_laurent (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] (r : R) :
    algebraMap R (LaurentSeries A) r = HahnSeries.C (algebraMap R A r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

noncomputable def polynomialAtInverseAlgHom (R : Type*) [CommSemiring R] :
    Polynomial R →ₐ[R] LaurentSeries R :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : R))

@[simp] theorem polynomialAtInverseAlgHom_apply (R : Type*) [CommSemiring R] (P : Polynomial R) :
    polynomialAtInverseAlgHom R P = polynomialAtInverse P := by
  classical
  change P.eval₂ (algebraMap R (LaurentSeries R)) (HahnSeries.single (-1 : ℤ) (1 : R)) = _
  rw [Polynomial.eval₂_eq_sum, polynomialAtInverse]
  simp only [Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro n _
  rw [algebraMap_laurent R R]
  change HahnSeries.single (0 : ℤ) (P.coeff n) *
    HahnSeries.single (-1 : ℤ) (1 : R) ^ n = _
  simp [HahnSeries.single_pow, HahnSeries.single_mul_single]

theorem polynomialAtInverse_mul {R : Type*} [CommSemiring R] (P Q : Polynomial R) :
    polynomialAtInverse (P * Q) = polynomialAtInverse P * polynomialAtInverse Q := by
  rw [← polynomialAtInverseAlgHom_apply R, map_mul, polynomialAtInverseAlgHom_apply,
    polynomialAtInverseAlgHom_apply]

@[simp] theorem polynomialAtInverse_C {R : Type*} [CommSemiring R] (a : R) :
    polynomialAtInverse (Polynomial.C a) = HahnSeries.C a :=
  polynomialAtInverse_monomial 0 a

@[simp] theorem polynomialAtInverse_X {R : Type*} [CommSemiring R] :
    polynomialAtInverse (Polynomial.X : Polynomial R) = HahnSeries.single (-1 : ℤ) 1 := by
  rw [← polynomialAtInverseAlgHom_apply R]
  exact Polynomial.aeval_X _

noncomputable def polynomialAtInverseAlgHomOver (R A : Type*)
    [CommSemiring R] [CommSemiring A] [Algebra R A] : Polynomial A →ₐ[R] LaurentSeries A where
  toRingHom := (polynomialAtInverseAlgHom A).toRingHom
  commutes' r := by
    change polynomialAtInverseAlgHom A (algebraMap R (Polynomial A) r) = algebraMap R (LaurentSeries A) r
    rw [Polynomial.algebraMap_apply, polynomialAtInverseAlgHom_apply, polynomialAtInverse_C,
      algebraMap_laurent]

@[simp] theorem polynomialAtInverseAlgHomOver_apply (R A : Type*)
    [CommSemiring R] [CommSemiring A] [Algebra R A] (P : Polynomial A) :
    polynomialAtInverseAlgHomOver R A P = polynomialAtInverse P :=
  polynomialAtInverseAlgHom_apply A P

end LeanSF
