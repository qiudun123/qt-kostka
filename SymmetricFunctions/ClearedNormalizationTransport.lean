module

public import SymmetricFunctions.PolynomialD0FieldTransport
public import SymmetricFunctions.ReciprocalD0Projectors
public import SymmetricFunctions.OneAlphabetBaseChange
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Exact scalar transport for cleared normalizations. A reciprocal nonzero witness suffices for classical normalization, but no such all-partition witness is asserted. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterClearedNormalization (n : ℕ) (μ : Nat.Partition n) :
    homogeneousSubmodule ParameterPolynomial n →ₗ[ParameterPolynomial] ParameterPolynomial :=
  ((oneAlphabet ParameterPolynomial).toLinearMap.comp
    (homogeneousSubmodule ParameterPolynomial n).subtype).comp (parameterClearedProjection n μ)

@[simp] theorem parameterClearedNormalization_apply (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    parameterClearedNormalization n μ f =
      oneAlphabet ParameterPolynomial (parameterClearedProjection n μ f).val := rfl

noncomputable def reciprocalClearedNormalization (n : ℕ) (μ : Nat.Partition n) :
    homogeneousSubmodule (LaurentPolynomial ℚ) n →ₗ[LaurentPolynomial ℚ] LaurentPolynomial ℚ :=
  ((oneAlphabet (LaurentPolynomial ℚ)).toLinearMap.comp
    (homogeneousSubmodule (LaurentPolynomial ℚ) n).subtype).comp (reciprocalClearedProjection n μ)

@[simp] theorem reciprocalClearedNormalization_apply (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    reciprocalClearedNormalization n μ f =
      oneAlphabet (LaurentPolynomial ℚ) (reciprocalClearedProjection n μ f).val := rfl

theorem reciprocalParameterMap_parameterClearedNormalization (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    reciprocalParameterMap (parameterClearedNormalization n μ f) =
    reciprocalClearedNormalization n μ (homogeneousCoefficientMap reciprocalParameterMap.toRingHom n f) := by
  rw [parameterClearedNormalization_apply, reciprocalClearedNormalization_apply]
  calc
    reciprocalParameterMap (oneAlphabet ParameterPolynomial (parameterClearedProjection n μ f).val) =
        oneAlphabet (LaurentPolynomial ℚ)
          (mapCoefficients reciprocalParameterMap.toRingHom (parameterClearedProjection n μ f).val) := by
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
        oneAlphabet_mapCoefficients reciprocalParameterMap.toRingHom
          (parameterClearedProjection n μ f).val
    _ = _ := by
      rw [← homogeneousCoefficientMap_coe reciprocalParameterMap.toRingHom n,
        homogeneousCoefficientMap_reciprocalClearedProjection]

theorem polynomialEmbedding_parameterClearedNormalization (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    algebraMap ParameterPolynomial RationalFunction (parameterClearedNormalization n μ f) =
    macdonaldNormalization n (D0ClearedProjection n μ
      (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n f)) := by
  rw [parameterClearedNormalization_apply, oneAlphabet_mapCoefficients, macdonaldNormalization_apply]
  rw [← homogeneousCoefficientMap_coe (algebraMap ParameterPolynomial RationalFunction) n,
    homogeneousCoefficientMap_parameterClearedProjection]

theorem macdonaldNormalization_monic_ne_zero_of_parameterWitness (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) (hf : parameterClearedNormalization n μ f ≠ 0) :
    macdonaldNormalization n (D0MonicEigenbasis n μ) ≠ 0 := by
  with_unfolding_all
    apply macdonaldNormalization_monic_ne_zero_of_clearedWitness n μ
      (homogeneousCoefficientMap (algebraMap ParameterPolynomial RationalFunction) n f)
    rw [← polynomialEmbedding_parameterClearedNormalization]
    intro hz
    apply hf
    exact polynomialEmbedding_injective (hz.trans (map_zero _).symm)

theorem macdonaldNormalization_monic_ne_zero_of_reciprocalWitness (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n)
    (hf : reciprocalClearedNormalization n μ f ≠ 0) :
    macdonaldNormalization n (D0MonicEigenbasis n μ) ≠ 0 := by
  obtain ⟨g, hg⟩ := reciprocalHomogeneousCoefficientMap_surjective n f
  apply macdonaldNormalization_monic_ne_zero_of_parameterWitness n μ g
  intro hz
  apply hf
  have h := congrArg reciprocalParameterMap hz
  rw [reciprocalParameterMap_parameterClearedNormalization, hg, map_zero] at h
  exact h

end LeanSF.CoefficientField
