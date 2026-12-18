module

public import SymmetricFunctions.ParameterAlphabet
public import SymmetricFunctions.VertexLaurent
public import SymmetricFunctions.VertexCommutator

/-! The concrete (1-q) and (1-t) variants of every integer Garsia–Haiman–Tesler mode. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def addOneMinusParameterAlphabet (i : Fin 2) :
    Symmetric →ₐ[RationalFunction] Polynomial Symmetric :=
  addScaledAlphabet RationalFunction (oneMinusParameterUnit i)

@[simp] theorem addOneMinusParameterAlphabet_powerSum (i : Fin 2) (j : ℕ+) :
    addOneMinusParameterAlphabet i (powerSum RationalFunction j) =
      Polynomial.C (powerSum RationalFunction j) +
        (1 - parameter i ^ (j : ℕ)) • (Polynomial.X ^ (j : ℕ) : Polynomial Symmetric) :=
  addScaledAlphabet_powerSum RationalFunction (oneMinusParameterUnit i) j

noncomputable def parameterD (i : Fin 2) (k : ℤ) : Symmetric →ₗ[RationalFunction] Symmetric :=
  vertexOperator RationalFunction (oneMinusParameterUnit i) k

theorem parameterD_laurent (i : Fin 2) (k : ℤ) (f : Symmetric) :
    parameterD i k f = (polynomialAtInverse (addOneMinusParameterAlphabet i f) *
      (vertexExteriorSeries RationalFunction : LaurentSeries Symmetric)).coeff k :=
  vertexOperator_eq_laurent_coeff RationalFunction (oneMinusParameterUnit i) k f

theorem parameterD_one_nat (i : Fin 2) (k : ℕ) :
    parameterD i k 1 = (-1 : RationalFunction) ^ k • elementary RationalFunction k := by
  rw [parameterD, vertexOperator_one, signedElementaryInt_natCast]

theorem parameterD_eq_zero_of_degree_lt (i : Fin 2) (k : ℤ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (hnk : (n : ℤ) + k < 0) : parameterD i k f = 0 :=
  vertexOperator_eq_zero_of_degree_lt RationalFunction (oneMinusParameterUnit i) k hf hnk

theorem parameterD_commutator_powerSum (i : Fin 2) (k : ℤ) (j : ℕ+) (f : Symmetric) :
    parameterD i k (powerSum RationalFunction j * f) - powerSum RationalFunction j * parameterD i k f =
      (1 - parameter i ^ (j : ℕ)) • parameterD i (k + j) f :=
  vertexOperator_commutator_powerSum RationalFunction (oneMinusParameterUnit i) k j f

theorem parameterD_commutator_elementary_one (i : Fin 2) (k : ℤ) (f : Symmetric) :
    parameterD i k (elementary RationalFunction 1 * f) - elementary RationalFunction 1 * parameterD i k f =
      (1 - parameter i) • parameterD i (k + 1) f := by
  have h := parameterD_commutator_powerSum i k 1 f
  simpa only [powerSum_one, PNat.val_ofNat, pow_one, PNat.one_coe, Nat.cast_one] using h

end LeanSF.CoefficientField
