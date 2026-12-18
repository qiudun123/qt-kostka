module

public import SymmetricFunctions.PolynomialMacdonaldModes
public import SymmetricFunctions.ReciprocalParameters
public import SymmetricFunctions.CoefficientSemilinearMap

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## ReciprocalMacdonaldModes -/

section

/-! Every actual polynomial Macdonald mode admits the legitimate reciprocal parameter specialization; the source homogeneous grading is preserved. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem reciprocalParameterMap_macdonaldD (k : ℤ) (f : SymmetricFunction ParameterPolynomial) :
    mapCoefficients reciprocalParameterMap.toRingHom (parameterPolynomialD k f) =
      directVertexOperator (LaurentPolynomial ℚ)
        (fun j => reciprocalParameterMap (parameterDenominatorPolynomial j)) k
        (mapCoefficients reciprocalParameterMap.toRingHom f) := by
  let : Algebra ParameterPolynomial (LaurentPolynomial ℚ) := reciprocalParameterMap.toRingHom.toAlgebra
  exact coefficientBaseChange_directVertexOperator ParameterPolynomial (LaurentPolynomial ℚ)
    parameterDenominatorPolynomial k f

theorem reciprocalParameterMap_macdonaldD_isHomogeneous (k : ℤ)
    {f : SymmetricFunction ParameterPolynomial} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (mapCoefficients reciprocalParameterMap.toRingHom (parameterPolynomialD k f))
      ((n : ℤ) + k).toNat :=
  mapCoefficients_isHomogeneous reciprocalParameterMap.toRingHom (parameterPolynomialD_isHomogeneous k hf)

end LeanSF.CoefficientField

end

/-! ## ReciprocalCoefficientLifts -/

section

/-! Every Laurent symmetric function, degree by degree, has a polynomial-parameter lift; hence all actual reciprocal D modes retain their grading. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

@[simp] theorem reciprocalParameterMap_C (a : ℚ) :
    reciprocalParameterMap (MvPolynomial.C a) = LaurentPolynomial.C a := by
  change reciprocalParameterMap (algebraMap ℚ ParameterPolynomial a) = _
  rw [AlgHom.commutes, ← LaurentPolynomial.C_eq_algebraMap]

theorem reciprocalParameterMap_surjective : Function.Surjective reciprocalParameterMap := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, by rw [map_add, hp, hq]⟩
  | C_mul_T z a =>
    cases z with
    | ofNat k =>
      refine ⟨MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ k, ?_⟩
      rw [map_mul, reciprocalParameterMap_C, map_pow, reciprocalParameterMap_X_one,
        LaurentPolynomial.T_pow, mul_one]
      rfl
    | negSucc k =>
      refine ⟨MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ (k + 1), ?_⟩
      rw [map_mul, reciprocalParameterMap_C, map_pow, reciprocalParameterMap_X_zero,
        LaurentPolynomial.T_pow, mul_neg_one]
      congr 2

theorem reciprocalHomogeneousCoefficientMap_surjective (n : ℕ) :
    Function.Surjective (homogeneousCoefficientMap reciprocalParameterMap.toRingHom n) :=
  homogeneousCoefficientMap_surjective reciprocalParameterMap.toRingHom
    reciprocalParameterMap_surjective n

noncomputable def reciprocalD (k : ℤ) :
    Module.End (LaurentPolynomial ℚ) (SymmetricFunction (LaurentPolynomial ℚ)) :=
  directVertexOperator (LaurentPolynomial ℚ)
    (fun j => reciprocalParameterMap (parameterDenominatorPolynomial j)) k

theorem reciprocalD_isHomogeneous (k : ℤ) {f : SymmetricFunction (LaurentPolynomial ℚ)}
    {n : ℕ} (hf : IsHomogeneous f n) : IsHomogeneous (reciprocalD k f) ((n : ℤ) + k).toNat := by
  obtain ⟨g, hg⟩ := reciprocalHomogeneousCoefficientMap_surjective n ⟨f, hf⟩
  have hgf : mapCoefficients reciprocalParameterMap.toRingHom g.val = f :=
    congrArg Subtype.val hg
  rw [← hgf]
  change IsHomogeneous (directVertexOperator (LaurentPolynomial ℚ) _ k _) _
  rw [← reciprocalParameterMap_macdonaldD]
  exact reciprocalParameterMap_macdonaldD_isHomogeneous k g.property

theorem reciprocalD_eq_zero_of_degree_lt (k : ℤ) {f : SymmetricFunction (LaurentPolynomial ℚ)}
    {n : ℕ} (hf : IsHomogeneous f n) (hnk : (n : ℤ) + k < 0) : reciprocalD k f = 0 := by
  obtain ⟨g, hg⟩ := reciprocalHomogeneousCoefficientMap_surjective n ⟨f, hf⟩
  have hgf : mapCoefficients reciprocalParameterMap.toRingHom g.val = f :=
    congrArg Subtype.val hg
  rw [← hgf]
  change directVertexOperator (LaurentPolynomial ℚ) _ k _ = 0
  rw [← reciprocalParameterMap_macdonaldD, parameterPolynomialD_eq_zero_of_degree_lt k g.property hnk,
    map_zero]

noncomputable def homogeneousReciprocalD0 (n : ℕ) :
    Module.End (LaurentPolynomial ℚ) (homogeneousSubmodule (LaurentPolynomial ℚ) n) where
  toFun f := ⟨reciprocalD 0 f.val, by
    have h := reciprocalD_isHomogeneous 0 f.property
    rw [add_zero, Int.toNat_natCast] at h
    exact h⟩
  map_add' f g := Subtype.ext ((reciprocalD 0).map_add f.val g.val)
  map_smul' r f := Subtype.ext ((reciprocalD 0).map_smul r f.val)

@[simp] theorem homogeneousReciprocalD0_coe (n : ℕ)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    (homogeneousReciprocalD0 n f).val = reciprocalD 0 f.val := rfl

end LeanSF.CoefficientField

end

