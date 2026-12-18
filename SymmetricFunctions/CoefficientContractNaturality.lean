module

public import SymmetricFunctions.PolynomialCoefficientContract
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Polynomial coefficient contraction commutes with actual algebra homomorphisms. -/

@[expose] public section

namespace LeanSF

theorem polynomialCoefficientContract_map (R A B : Type*) [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (c : ℕ → A) (P : Polynomial A) :
    φ (polynomialCoefficientContract R A c P) =
      polynomialCoefficientContract R B (fun r => φ (c r)) (Polynomial.mapAlgHom φ P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial r a =>
    rw [polynomialCoefficientContract_monomial, map_mul, Polynomial.coe_mapAlgHom,
      Polynomial.map_monomial, polynomialCoefficientContract_monomial]
    rfl

end LeanSF
