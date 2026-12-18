module

public import SymmetricFunctions.PolynomialD0Projectors
public import SymmetricFunctions.D0SpectralProjections
import all Mathlib.RingTheory.OreLocalization.Basic
import all SymmetricFunctions.D0SpectralProjections

/-! Faithful coefficient extension identifies actual polynomial cleared projectors with the original D0 spectral projectors. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem homogeneousCoefficientMap_parameterD0 (n : ℕ)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n
      (homogeneousParameterD0 n f) =
    D0SpectralEnd n (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n f) := by
  with_unfolding_all
    apply Subtype.ext
    rw [homogeneousCoefficientMap_coe, homogeneousParameterD0_coe, D0SpectralEnd_coe,
      homogeneousCoefficientMap_coe]
    exact coefficientBaseChange_parameterPolynomialD 0 f.val

theorem homogeneousCoefficientMap_parameterD0_aeval (n : ℕ) (p : Polynomial ParameterPolynomial)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n
      (Polynomial.aeval (homogeneousParameterD0 n) p f) =
    Polynomial.aeval (D0SpectralEnd n) (p.map (algebraMap ParameterPolynomial RationalFunction))
      (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n f) := by
  with_unfolding_all
    exact semilinear_aeval_apply (algebraMap ParameterPolynomial RationalFunction)
      (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n)
      (homogeneousParameterD0 n) (D0SpectralEnd n) (homogeneousCoefficientMap_parameterD0 n) p f

theorem homogeneousCoefficientMap_parameterClearedProjection (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n
      (parameterClearedProjection n μ f) =
    D0ClearedProjection n μ
      (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n f) := by
  with_unfolding_all
    simpa only [parameterClearedProjection, polynomialEmbedding_parameterClearedD0Polynomial,
      D0ClearedProjection] using
      homogeneousCoefficientMap_parameterD0_aeval n (parameterClearedD0Polynomial n μ) f

theorem coefficientBaseChange_parameterClearedProjection (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    coefficientBaseChange ParameterPolynomial RationalFunction
      (parameterPolynomialClearedProjection n μ f.val) =
    (D0ClearedProjection n μ
      (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n f)).val := by
  have h := congrArg Subtype.val (homogeneousCoefficientMap_parameterClearedProjection n μ f)
  simpa only [homogeneousCoefficientMap_coe, parameterClearedProjection_coe,
    coefficientBaseChange_apply] using h

end LeanSF.CoefficientField
