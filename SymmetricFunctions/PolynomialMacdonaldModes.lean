module

public import SymmetricFunctions.DirectVertexOperator
public import SymmetricFunctions.CoefficientGradingReflection
public import SymmetricFunctions.D0Operator

/-! Actual Macdonald modes defined over Q[q,t], before localization, with faithful scalar-extension agreement and genuine homogeneous maps. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterDenominatorPolynomial (k : ℕ+) : ParameterPolynomial :=
  (1 - MvPolynomial.X 0 ^ (k : ℕ)) * (1 - MvPolynomial.X 1 ^ (k : ℕ))

theorem polynomialEmbedding_parameterDenominatorPolynomial (k : ℕ+) :
    algebraMap ParameterPolynomial RationalFunction (parameterDenominatorPolynomial k) =
      (denominatorUnit k : RationalFunction) := by
  change algebraMap ParameterPolynomial RationalFunction (parameterDenominatorPolynomial k) =
    plethysticDenominator k
  simp only [parameterDenominatorPolynomial, map_mul, map_sub, map_one, map_pow,
    plethysticDenominator, q, t, parameter]

noncomputable def parameterPolynomialD (k : ℤ) :
    SymmetricFunction ParameterPolynomial →ₗ[ParameterPolynomial] SymmetricFunction ParameterPolynomial :=
  directVertexOperator ParameterPolynomial parameterDenominatorPolynomial k

theorem coefficientBaseChange_parameterPolynomialD (k : ℤ) (f : SymmetricFunction ParameterPolynomial) :
    coefficientBaseChange ParameterPolynomial RationalFunction (parameterPolynomialD k f) =
      macdonaldD k (coefficientBaseChange ParameterPolynomial RationalFunction f) := by
  have h := coefficientBaseChange_directVertexOperator ParameterPolynomial RationalFunction
    parameterDenominatorPolynomial k f
  have hw : (fun j => algebraMap ParameterPolynomial RationalFunction (parameterDenominatorPolynomial j)) =
      (fun j => (denominatorUnit j : RationalFunction)) :=
    funext polynomialEmbedding_parameterDenominatorPolynomial
  rw [hw, directVertexOperator_units] at h
  exact h

theorem parameterPolynomialD_isHomogeneous (k : ℤ) {f : SymmetricFunction ParameterPolynomial}
    {n : ℕ} (hf : IsHomogeneous f n) : IsHomogeneous (parameterPolynomialD k f) ((n : ℤ) + k).toNat := by
  apply (coefficientBaseChange_isHomogeneous_iff ParameterPolynomial RationalFunction
    polynomialEmbedding_injective _ _).mp
  rw [coefficientBaseChange_parameterPolynomialD]
  exact macdonaldD_isHomogeneous k
    (mapCoefficients_isHomogeneous (algebraMap ParameterPolynomial RationalFunction) hf)

theorem parameterPolynomialD_eq_zero_of_degree_lt (k : ℤ) {f : SymmetricFunction ParameterPolynomial}
    {n : ℕ} (hf : IsHomogeneous f n) (hnk : (n : ℤ) + k < 0) : parameterPolynomialD k f = 0 := by
  apply coefficientBaseChange_injective ParameterPolynomial RationalFunction polynomialEmbedding_injective
  rw [coefficientBaseChange_parameterPolynomialD, map_zero]
  exact macdonaldD_eq_zero_of_degree_lt k
    (mapCoefficients_isHomogeneous (algebraMap ParameterPolynomial RationalFunction) hf) hnk

noncomputable def homogeneousParameterPolynomialD (k : ℤ) (n : ℕ) :
    homogeneousSubmodule ParameterPolynomial n →ₗ[ParameterPolynomial]
      homogeneousSubmodule ParameterPolynomial ((n : ℤ) + k).toNat :=
  ((parameterPolynomialD k).comp (homogeneousSubmodule ParameterPolynomial n).subtype).codRestrict
    (homogeneousSubmodule ParameterPolynomial ((n : ℤ) + k).toNat)
    (fun f => parameterPolynomialD_isHomogeneous k f.property)

theorem homogeneousParameterPolynomialD_coe (k : ℤ) (n : ℕ)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    (homogeneousParameterPolynomialD k n f).val = parameterPolynomialD k f.val := rfl

theorem homogeneousParameterPolynomialD_eq_zero (k : ℤ) (n : ℕ) (hnk : (n : ℤ) + k < 0) :
    homogeneousParameterPolynomialD k n = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact parameterPolynomialD_eq_zero_of_degree_lt k f.property hnk

end LeanSF.CoefficientField
