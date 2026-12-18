module

public import SymmetricFunctions.ScaledKernelVertex
public import SymmetricFunctions.PolynomialMacdonaldModes
public import SymmetricFunctions.ParameterAlphabet

/-! Actual parameter-conjugated D modes over Q[q,t], before all parameter inverses. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def oneMinusParameterPolynomial (i : Fin 2) (j : ℕ+) : ParameterPolynomial :=
  1 - MvPolynomial.X i ^ (j : ℕ)

theorem polynomialEmbedding_oneMinusParameterPolynomial (i : Fin 2) (j : ℕ+) :
    algebraMap ParameterPolynomial RationalFunction (oneMinusParameterPolynomial i j) =
      (oneMinusParameterUnit i j : RationalFunction) := by
  simp only [oneMinusParameterPolynomial, map_sub, map_one, map_pow,
    oneMinusParameterUnit, Units.val_mk0, parameter]

theorem oneMinusParameterPolynomial_mul_rev (i : Fin 2) (j : ℕ+) :
    oneMinusParameterPolynomial i j * oneMinusParameterPolynomial i.rev j =
      parameterDenominatorPolynomial j := by
  fin_cases i
  · rfl
  · change (1 - MvPolynomial.X (1 : Fin 2) ^ (j : ℕ)) * (1 - MvPolynomial.X 0 ^ (j : ℕ)) = _
    exact mul_comm _ _

noncomputable def parameterConjugatedD (i : Fin 2) (k : ℤ) :
    Module.End ParameterPolynomial (SymmetricFunction ParameterPolynomial) :=
  scaledKernelVertex ParameterPolynomial (oneMinusParameterPolynomial i)
    (oneMinusParameterPolynomial i.rev) k

theorem parameterConjugatedD_intertwines (i : Fin 2) (k : ℤ)
    (f : SymmetricFunction ParameterPolynomial) :
    powerScale ParameterPolynomial (oneMinusParameterPolynomial i) (parameterPolynomialD k f) =
      parameterConjugatedD i k (powerScale ParameterPolynomial (oneMinusParameterPolynomial i) f) := by
  have h := powerScale_directVertexOperator ParameterPolynomial (oneMinusParameterPolynomial i)
    (oneMinusParameterPolynomial i.rev) k f
  simpa only [parameterPolynomialD, parameterConjugatedD,
    oneMinusParameterPolynomial_mul_rev] using h

theorem coefficientBaseChange_parameterConjugatedD (i : Fin 2) (k : ℤ)
    (f : SymmetricFunction ParameterPolynomial) :
    coefficientBaseChange ParameterPolynomial RationalFunction (parameterConjugatedD i k f) =
      oneMinusParameter i (macdonaldD k
        (inverseOneMinusParameter i (coefficientBaseChange ParameterPolynomial RationalFunction f))) := by
  rw [parameterConjugatedD, coefficientBaseChange_scaledKernelVertex]
  have ha : (fun j => algebraMap ParameterPolynomial RationalFunction (oneMinusParameterPolynomial i j)) =
      (fun j => (oneMinusParameterUnit i j : RationalFunction)) :=
    funext (polynomialEmbedding_oneMinusParameterPolynomial i)
  have hb : (fun j => algebraMap ParameterPolynomial RationalFunction (oneMinusParameterPolynomial i.rev j)) =
      (fun j => (oneMinusParameterUnit i.rev j : RationalFunction)) :=
    funext (polynomialEmbedding_oneMinusParameterPolynomial i.rev)
  rw [ha, hb, scaledKernelVertex_conjugate]
  have hw : (fun j => (oneMinusParameterUnit i j : RationalFunction) *
      (oneMinusParameterUnit i.rev j : RationalFunction)) =
      (fun j => (denominatorUnit j : RationalFunction)) := by
    funext j
    rw [← polynomialEmbedding_oneMinusParameterPolynomial,
      ← polynomialEmbedding_oneMinusParameterPolynomial, ← map_mul,
      oneMinusParameterPolynomial_mul_rev, polynomialEmbedding_parameterDenominatorPolynomial]
  rw [hw, directVertexOperator_units]
  rfl

theorem parameterConjugatedD_isHomogeneous (i : Fin 2) (k : ℤ)
    {f : SymmetricFunction ParameterPolynomial} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (parameterConjugatedD i k f) ((n : ℤ) + k).toNat := by
  apply (coefficientBaseChange_isHomogeneous_iff ParameterPolynomial RationalFunction
    polynomialEmbedding_injective _ _).mp
  rw [coefficientBaseChange_parameterConjugatedD]
  exact oneMinusParameter_isHomogeneous i (macdonaldD_isHomogeneous k
    (inverseOneMinusParameter_isHomogeneous i
      (mapCoefficients_isHomogeneous (algebraMap ParameterPolynomial RationalFunction) hf)))

theorem parameterConjugatedD_eq_zero_of_degree_lt (i : Fin 2) (k : ℤ)
    {f : SymmetricFunction ParameterPolynomial} {n : ℕ} (hf : IsHomogeneous f n)
    (hnk : (n : ℤ) + k < 0) : parameterConjugatedD i k f = 0 := by
  apply coefficientBaseChange_injective ParameterPolynomial RationalFunction polynomialEmbedding_injective
  rw [coefficientBaseChange_parameterConjugatedD, map_zero, coefficientBaseChange_apply,
    macdonaldD_eq_zero_of_degree_lt k
      (inverseOneMinusParameter_isHomogeneous i
        (mapCoefficients_isHomogeneous (algebraMap ParameterPolynomial RationalFunction) hf)) hnk,
    map_zero]

noncomputable def homogeneousParameterConjugatedD (i : Fin 2) (k : ℤ) (n : ℕ) :
    homogeneousSubmodule ParameterPolynomial n →ₗ[ParameterPolynomial]
      homogeneousSubmodule ParameterPolynomial ((n : ℤ) + k).toNat where
  toFun f := ⟨parameterConjugatedD i k f.val, parameterConjugatedD_isHomogeneous i k f.property⟩
  map_add' f g := Subtype.ext ((parameterConjugatedD i k).map_add f.val g.val)
  map_smul' r f := Subtype.ext ((parameterConjugatedD i k).map_smul r f.val)

@[simp] theorem homogeneousParameterConjugatedD_coe (i : Fin 2) (k : ℤ) (n : ℕ)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    (homogeneousParameterConjugatedD i k n f).val = parameterConjugatedD i k f.val := rfl

end LeanSF.CoefficientField
