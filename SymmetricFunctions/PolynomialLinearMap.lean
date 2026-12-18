module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff

/-! Coefficientwise extension of a linear map, with genuine scalar-polynomial compatibility. -/

@[expose] public section

namespace LeanSF

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]

section Module

variable [Module R A] [Module R B]

noncomputable def polynomialLinearMap (f : A →ₗ[R] B) : Polynomial A →ₗ[R] Polynomial B :=
  Polynomial.lsum (fun n =>
    { toFun := fun a => Polynomial.monomial n (f a)
      map_add' := by intro a b; rw [map_add, map_add]
      map_smul' := by intro r a; simp only [map_smul, Polynomial.smul_monomial, RingHom.id_apply] })

@[simp] theorem polynomialLinearMap_monomial (f : A →ₗ[R] B) (n : ℕ) (a : A) :
    polynomialLinearMap f (Polynomial.monomial n a) = Polynomial.monomial n (f a) := by
  change (Polynomial.monomial n a).sum (fun n a => Polynomial.monomial n (f a)) = _
  exact Polynomial.sum_monomial_index a _ (by rw [map_zero, map_zero])

@[simp] theorem polynomialLinearMap_coeff (f : A →ₗ[R] B) (P : Polynomial A) (n : ℕ) :
    (polynomialLinearMap f P).coeff n = f (P.coeff n) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, hP, hQ]
  | monomial j a =>
    rw [polynomialLinearMap_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp only [map_zero]

end Module

theorem polynomialLinearMap_map_mul_C [Algebra R A] [Algebra R B]
    (f : A →ₗ[R] B) (P : Polynomial R) (a : A) :
    polynomialLinearMap f (Polynomial.map (algebraMap R A) P * Polynomial.C a) =
      Polynomial.map (algebraMap R B) P * Polynomial.C (f a) := by
  ext n
  rw [polynomialLinearMap_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
    Polynomial.coeff_map, Polynomial.coeff_map]
  simpa only [Algebra.smul_def] using f.map_smul (P.coeff n) a

end LeanSF
