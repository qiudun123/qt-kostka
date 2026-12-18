module

public import SymmetricFunctions.PolynomialD0Projectors
public import SymmetricFunctions.ReciprocalCoefficientLifts

/-! Actual cleared D0 projectors specialize to Laurent coefficients on the whole homogeneous space. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def reciprocalClearedD0Polynomial (n : ℕ) (μ : Nat.Partition n) :
    Polynomial (LaurentPolynomial ℚ) :=
  ∏ ν ∈ Finset.univ.erase μ,
    (Polynomial.X - Polynomial.C (reciprocalParameterMap (partitionCandidatePolynomial ν)))

theorem reciprocalParameterMap_parameterClearedD0Polynomial (n : ℕ) (μ : Nat.Partition n) :
    (parameterClearedD0Polynomial n μ).map reciprocalParameterMap.toRingHom =
      reciprocalClearedD0Polynomial n μ := by
  simp only [parameterClearedD0Polynomial, reciprocalClearedD0Polynomial, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

noncomputable def reciprocalPolynomialClearedProjection (n : ℕ) (μ : Nat.Partition n) :
    Module.End (LaurentPolynomial ℚ) (SymmetricFunction (LaurentPolynomial ℚ)) :=
  Polynomial.aeval (reciprocalD 0) (reciprocalClearedD0Polynomial n μ)

noncomputable def reciprocalClearedProjection (n : ℕ) (μ : Nat.Partition n) :
    Module.End (LaurentPolynomial ℚ) (homogeneousSubmodule (LaurentPolynomial ℚ) n) :=
  Polynomial.aeval (homogeneousReciprocalD0 n) (reciprocalClearedD0Polynomial n μ)

theorem homogeneousReciprocalD0_aeval_coe (n : ℕ) (p : Polynomial (LaurentPolynomial ℚ))
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    (Polynomial.aeval (homogeneousReciprocalD0 n) p f).val =
      Polynomial.aeval (reciprocalD 0) p f.val := by
  simpa only [Polynomial.map_id, Submodule.subtype_apply] using
    semilinear_aeval_apply (RingHom.id (LaurentPolynomial ℚ))
      (homogeneousSubmodule (LaurentPolynomial ℚ) n).subtype (homogeneousReciprocalD0 n)
      (reciprocalD 0) (homogeneousReciprocalD0_coe n) p f

theorem reciprocalClearedProjection_coe (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    (reciprocalClearedProjection n μ f).val = reciprocalPolynomialClearedProjection n μ f.val :=
  homogeneousReciprocalD0_aeval_coe n (reciprocalClearedD0Polynomial n μ) f

theorem reciprocalPolynomialClearedProjection_isHomogeneous (n : ℕ) (μ : Nat.Partition n)
    {f : SymmetricFunction (LaurentPolynomial ℚ)} (hf : IsHomogeneous f n) :
    IsHomogeneous (reciprocalPolynomialClearedProjection n μ f) n := by
  have h : IsHomogeneous (reciprocalClearedProjection n μ ⟨f, hf⟩).val n :=
    (reciprocalClearedProjection n μ ⟨f, hf⟩).property
  simpa only [reciprocalClearedProjection_coe] using h

theorem homogeneousCoefficientMap_reciprocalD0 (n : ℕ)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    homogeneousCoefficientMap reciprocalParameterMap.toRingHom n (homogeneousParameterD0 n f) =
    homogeneousReciprocalD0 n (homogeneousCoefficientMap reciprocalParameterMap.toRingHom n f) := by
  apply Subtype.ext
  rw [homogeneousCoefficientMap_coe, homogeneousParameterD0_coe, homogeneousReciprocalD0_coe,
    homogeneousCoefficientMap_coe]
  exact reciprocalParameterMap_macdonaldD 0 f.val

theorem homogeneousCoefficientMap_reciprocalD0_aeval (n : ℕ) (p : Polynomial ParameterPolynomial)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    homogeneousCoefficientMap reciprocalParameterMap.toRingHom n
      (Polynomial.aeval (homogeneousParameterD0 n) p f) =
    Polynomial.aeval (homogeneousReciprocalD0 n) (p.map reciprocalParameterMap.toRingHom)
      (homogeneousCoefficientMap reciprocalParameterMap.toRingHom n f) := by
  exact semilinear_aeval_apply reciprocalParameterMap.toRingHom
    (homogeneousCoefficientMap reciprocalParameterMap.toRingHom n)
    (homogeneousParameterD0 n) (homogeneousReciprocalD0 n)
    (homogeneousCoefficientMap_reciprocalD0 n) p f

theorem homogeneousCoefficientMap_reciprocalClearedProjection (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ParameterPolynomial n) :
    homogeneousCoefficientMap reciprocalParameterMap.toRingHom n (parameterClearedProjection n μ f) =
    reciprocalClearedProjection n μ (homogeneousCoefficientMap reciprocalParameterMap.toRingHom n f) := by
  simpa only [parameterClearedProjection, reciprocalParameterMap_parameterClearedD0Polynomial,
    reciprocalClearedProjection] using
    homogeneousCoefficientMap_reciprocalD0_aeval n (parameterClearedD0Polynomial n μ) f

theorem reciprocalParameterMap_parameterPolynomialClearedProjection (n : ℕ) (μ : Nat.Partition n)
    (f : SymmetricFunction ParameterPolynomial) :
    mapCoefficients reciprocalParameterMap.toRingHom (parameterPolynomialClearedProjection n μ f) =
    reciprocalPolynomialClearedProjection n μ (mapCoefficients reciprocalParameterMap.toRingHom f) := by
  simpa only [coefficientSemilinearMap_apply, parameterPolynomialClearedProjection,
    reciprocalPolynomialClearedProjection, reciprocalParameterMap_parameterClearedD0Polynomial] using
    semilinear_aeval_apply reciprocalParameterMap.toRingHom
      (coefficientSemilinearMap reciprocalParameterMap.toRingHom)
      (parameterPolynomialD 0) (reciprocalD 0) (reciprocalParameterMap_macdonaldD 0)
      (parameterClearedD0Polynomial n μ) f

noncomputable def reciprocalD0DifferenceProduct (n : ℕ) (μ : Nat.Partition n) : LaurentPolynomial ℚ :=
  ∏ ν ∈ Finset.univ.erase μ,
    (reciprocalParameterMap (partitionCandidatePolynomial μ) -
      reciprocalParameterMap (partitionCandidatePolynomial ν))

theorem reciprocalD0DifferenceProduct_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    reciprocalD0DifferenceProduct n μ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ν hν
  apply sub_ne_zero.mpr
  intro h
  exact (Finset.mem_erase.mp hν).1 ((reciprocalParameterMap_partition_injective n h).symm)

end LeanSF.CoefficientField
