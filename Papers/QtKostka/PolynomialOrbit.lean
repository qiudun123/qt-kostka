module

public import Papers.QtKostka.PolynomialExchange
public import SymmetricFunctions.Core.Macdonald

/-!
# Faithful orbit evaluation for polynomial operators

Evaluate at all permutations of algebraically independent coordinates.
The identity permutation is the injection into the fraction field itself.
Thus the orbit relations prove the equations before any specialization,
in particular over the integer polynomial ring in the Hecke parameter.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial FiniteKernel

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Ordered polynomial operators, with either of the two variable conventions. -/
noncomputable def polynomialOperator (n : ℕ) (t : R) (rev : Bool) (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  polynomialExchange t (fromLetter_ne rev i)

/-- The coefficient map to the fraction field of the multivariate polynomial ring. -/
noncomputable def orbitScalar (n : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    R →+* FractionRing (MvPolynomial (Fin n) R) :=
  (algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R))).comp C

/-- Simultaneous evaluation at all permutations of the independent coordinates. -/
noncomputable def symbolicOrbit (n : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    MvPolynomial (Fin n) R →+* (StandardWord n → FractionRing (MvPolynomial (Fin n) R)) :=
  RingHom.pi fun T => eval₂Hom (orbitScalar n R) (wordCoordinates (independentNode R) T)

/-- Evaluation at the identity word recovers the image in the fraction field. -/
theorem symbolicOrbit_one (p : MvPolynomial (Fin n) R) :
    symbolicOrbit n R p 1 =
      algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R)) p := by
  have h : eval₂Hom (orbitScalar n R) (independentNode R : Fin n → _) =
      algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R)) := by
    ext
    · rw [RingHom.comp_apply, eval₂Hom_C]
      rfl
    · rw [eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h p

/-- Unlike evaluation at a single finite orbit, this evaluation is faithful. -/
theorem symbolicOrbit_injective (n : ℕ) (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective (symbolicOrbit n R) := by
  intro p q h
  have he := congrFun h 1
  rw [symbolicOrbit_one, symbolicOrbit_one] at he
  exact IsFractionRing.injective _ _ he

/-- Scalar compatibility of the faithful evaluation map. -/
theorem symbolicOrbit_smul (a : R) (p : MvPolynomial (Fin n) R) :
    symbolicOrbit n R (a • p) = orbitScalar n R a • symbolicOrbit n R p := by
  funext T
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, Pi.mul_apply, Pi.smul_apply,
    smul_eq_mul]
  exact congrArg (· * symbolicOrbit n R p T)
    (eval₂Hom_C (orbitScalar n R) (wordCoordinates (independentNode R) T) a)

/-- The polynomial operator intertwines with the same exchange on independent points. -/
theorem symbolicOrbit_operator (t : R) (rev : Bool) (i : Fin (n - 1))
    (p : MvPolynomial (Fin n) R) :
    symbolicOrbit n R (polynomialOperator n t rev i p) =
      orbitOperator (orbitScalar n R t) (independentNode R) rev i (symbolicOrbit n R p) := by
  funext T
  exact polynomialExchange_eval (orbitScalar n R) t (fromLetter_ne rev i)
    independentNode_injective p T

/-- The three equations on the polynomial ring, prior to reduction modulo two. -/
theorem polynomialOperator_relations (n : ℕ) (t : R) (rev : Bool) :
    TypeAHecke.Relations n t (polynomialOperator n t rev) := by
  have hn : Function.Injective (independentNode R : Fin n → _) := independentNode_injective
  obtain ⟨hq, hb, hd⟩ := orbitOperator_relations (orbitScalar n R t) hn rev
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · apply LinearMap.ext
    intro p
    apply symbolicOrbit_injective
    change symbolicOrbit n R (polynomialOperator n t rev i (polynomialOperator n t rev i p)) =
      symbolicOrbit n R ((t - 1) • polynomialOperator n t rev i p + t • p)
    rw [map_add, symbolicOrbit_smul, symbolicOrbit_smul, map_sub, map_one]
    simp only [symbolicOrbit_operator]
    exact DFunLike.congr_fun (hq i) (symbolicOrbit n R p)
  · apply LinearMap.ext
    intro p
    apply symbolicOrbit_injective
    simp only [Module.End.mul_apply, symbolicOrbit_operator]
    exact DFunLike.congr_fun (hb i j hij) (symbolicOrbit n R p)
  · apply LinearMap.ext
    intro p
    apply symbolicOrbit_injective
    simp only [Module.End.mul_apply, symbolicOrbit_operator]
    exact DFunLike.congr_fun (hd i j hij) (symbolicOrbit n R p)

/-- The indeterminate-parameter equations over the exact ring ℤ[t]. -/
theorem integerPolynomial_relations (n : ℕ) (rev : Bool) :
    TypeAHecke.Relations n (Polynomial.X : Polynomial ℤ)
      (polynomialOperator n (Polynomial.X : Polynomial ℤ) rev) :=
  polynomialOperator_relations _ _ _

end LeanSF.QtKostka
