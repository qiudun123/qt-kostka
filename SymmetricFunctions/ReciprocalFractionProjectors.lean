module

public import SymmetricFunctions.ReciprocalSchurAction
public import SymmetricFunctions.LaurentPowerNonzero
public import SymmetricFunctions.GeometricAlphabet
public import Mathlib.RingTheory.Localization.FractionRing
public import SymmetricFunctions.HomogeneousPowerScale
public import SymmetricFunctions.GeometricSchurNonvanishing
public import SymmetricFunctions.ClearedNormalizationTransport
public import SymmetricFunctions.CompleteBasisBaseChange
public import SymmetricFunctions.BasisNonzeroWitness

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## ReciprocalSchurBaseChange -/

section

/-! Actual stable reciprocal Schur eigenaction is preserved by arbitrary coefficient extension. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem reciprocalConjugatedD_schur_baseChange (S : Type*) [CommRing S] [Algebra ℚ S]
    [Algebra (LaurentPolynomial ℚ) S] {n : ℕ} (μ : Nat.Partition n) :
    scaledKernelVertex S
      (fun j => algebraMap (LaurentPolynomial ℚ) S (reciprocalParameterMap (oneMinusParameterPolynomial 0 j)))
      (fun j => algebraMap (LaurentPolynomial ℚ) S (reciprocalParameterMap (oneMinusParameterPolynomial (0 : Fin 2).rev j)))
      0 (schur S μ) =
      algebraMap (LaurentPolynomial ℚ) S (reciprocalParameterMap (partitionCandidatePolynomial μ)) • schur S μ := by
  have h := congrArg (coefficientBaseChange (LaurentPolynomial ℚ) S) (reciprocalConjugatedD_zero_schur μ)
  rw [reciprocalConjugatedD, coefficientBaseChange_scaledKernelVertex, coefficientBaseChange_smul] at h
  simpa only [coefficientBaseChange_apply, mapCoefficients_schur] using h

end LeanSF.CoefficientField

end

/-! ## ReciprocalFractionField -/

section

/-! The actual Laurent fraction field provides legitimate inverse geometric weights. It is not a reciprocal evaluation of the full field Q(q,t). -/

@[expose] public section

namespace LeanSF.CoefficientField

abbrev ReciprocalFractionField := FractionRing (LaurentPolynomial ℚ)

noncomputable def reciprocalFractionEmbedding : LaurentPolynomial ℚ →ₐ[ℚ] ReciprocalFractionField :=
  IsScalarTower.toAlgHom ℚ (LaurentPolynomial ℚ) ReciprocalFractionField

theorem reciprocalFractionEmbedding_injective : Function.Injective reciprocalFractionEmbedding :=
  IsFractionRing.injective _ _

noncomputable def reciprocalFractionQ : ReciprocalFractionField :=
  reciprocalFractionEmbedding (LaurentPolynomial.T (-1))

theorem reciprocalFractionQ_pow_ne_one (k : ℕ) (hk : 0 < k) : reciprocalFractionQ ^ k ≠ 1 := by
  intro h
  apply laurentT_pow_ne_one ℚ (-1) (by decide) k hk
  apply reciprocalFractionEmbedding_injective
  simpa only [map_pow, map_one, reciprocalFractionQ] using h

theorem one_sub_reciprocalFractionQ_pow_ne_zero (j : ℕ+) :
    1 - reciprocalFractionQ ^ (j : ℕ) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (reciprocalFractionQ_pow_ne_one j j.property))

noncomputable def reciprocalFractionScale :
    SymmetricFunction ReciprocalFractionField ≃ₐ[ReciprocalFractionField]
      SymmetricFunction ReciprocalFractionField :=
  SymmetricFunction.powerScaleEquiv ReciprocalFractionField
    (SymmetricFunction.oneMinusPowerUnit ReciprocalFractionField reciprocalFractionQ
      one_sub_reciprocalFractionQ_pow_ne_zero)

@[simp] theorem reciprocalFractionScale_powerSum (j : ℕ+) :
    reciprocalFractionScale (SymmetricFunction.powerSum ReciprocalFractionField j) =
      (1 - reciprocalFractionQ ^ (j : ℕ)) • SymmetricFunction.powerSum ReciprocalFractionField j :=
  SymmetricFunction.powerScaleEquiv_powerSum ReciprocalFractionField _ j

@[simp] theorem reciprocalFractionScale_symm_powerSum (j : ℕ+) :
    reciprocalFractionScale.symm (SymmetricFunction.powerSum ReciprocalFractionField j) =
      (1 - reciprocalFractionQ ^ (j : ℕ))⁻¹ • SymmetricFunction.powerSum ReciprocalFractionField j := by
  simp only [reciprocalFractionScale, SymmetricFunction.powerScaleEquiv_symm_powerSum,
    SymmetricFunction.oneMinusPowerUnit, Units.val_inv_eq_inv_val, Units.val_mk0]

end LeanSF.CoefficientField

end

/-! ## ReciprocalFractionModes -/

section

/-! Genuine reciprocal vertex modes over the actual Laurent fraction field and the proved inverse-scaling conjugacy. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def reciprocalFractionD (k : ℤ) :
    Module.End ReciprocalFractionField (SymmetricFunction ReciprocalFractionField) :=
  directVertexOperator ReciprocalFractionField
    (fun j => algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
      (reciprocalParameterMap (parameterDenominatorPolynomial j))) k

noncomputable def reciprocalFractionConjugatedD (i : Fin 2) (k : ℤ) :
    Module.End ReciprocalFractionField (SymmetricFunction ReciprocalFractionField) :=
  scaledKernelVertex ReciprocalFractionField
    (fun j => algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
      (reciprocalParameterMap (oneMinusParameterPolynomial i j)))
    (fun j => algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
      (reciprocalParameterMap (oneMinusParameterPolynomial i.rev j))) k

theorem coefficientBaseChange_reciprocalD (k : ℤ) (f : SymmetricFunction (LaurentPolynomial ℚ)) :
    coefficientBaseChange (LaurentPolynomial ℚ) ReciprocalFractionField (reciprocalD k f) =
      reciprocalFractionD k (coefficientBaseChange (LaurentPolynomial ℚ) ReciprocalFractionField f) :=
  coefficientBaseChange_directVertexOperator (LaurentPolynomial ℚ) ReciprocalFractionField _ k f

theorem coefficientBaseChange_reciprocalConjugatedD (i : Fin 2) (k : ℤ)
    (f : SymmetricFunction (LaurentPolynomial ℚ)) :
    coefficientBaseChange (LaurentPolynomial ℚ) ReciprocalFractionField (reciprocalConjugatedD i k f) =
      reciprocalFractionConjugatedD i k (coefficientBaseChange (LaurentPolynomial ℚ) ReciprocalFractionField f) :=
  coefficientBaseChange_scaledKernelVertex (LaurentPolynomial ℚ) ReciprocalFractionField _ _ k f

theorem reciprocalFractionQ_weight (j : ℕ+) :
    algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
        (reciprocalParameterMap (oneMinusParameterPolynomial 0 j)) =
      (oneMinusPowerUnit ReciprocalFractionField reciprocalFractionQ
        one_sub_reciprocalFractionQ_pow_ne_zero j : ReciprocalFractionField) := by
  change algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
      (reciprocalParameterMap (oneMinusParameterPolynomial 0 j)) =
    1 - (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField (LaurentPolynomial.T (-1))) ^ (j : ℕ)
  simp only [oneMinusParameterPolynomial, map_sub, map_one, map_pow, reciprocalParameterMap_X_zero]

theorem reciprocalFractionConjugatedD_conjugate (k : ℤ) (f : SymmetricFunction ReciprocalFractionField) :
    reciprocalFractionConjugatedD 0 k f =
      reciprocalFractionScale (reciprocalFractionD k (reciprocalFractionScale.symm f)) := by
  rw [reciprocalFractionConjugatedD, funext reciprocalFractionQ_weight, scaledKernelVertex_conjugate]
  have hw : (fun j =>
      (oneMinusPowerUnit ReciprocalFractionField reciprocalFractionQ
        one_sub_reciprocalFractionQ_pow_ne_zero j : ReciprocalFractionField) *
      algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
        (reciprocalParameterMap (oneMinusParameterPolynomial (0 : Fin 2).rev j))) =
      (fun j => algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
        (reciprocalParameterMap (parameterDenominatorPolynomial j))) := by
    funext j
    rw [← reciprocalFractionQ_weight, ← map_mul, ← map_mul, oneMinusParameterPolynomial_mul_rev]
  rw [hw]
  rfl

theorem reciprocalFractionConjugatedD_schur {n : ℕ} (μ : Nat.Partition n) :
    reciprocalFractionConjugatedD 0 0 (schur ReciprocalFractionField μ) =
      algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
        (reciprocalParameterMap (partitionCandidatePolynomial μ)) • schur ReciprocalFractionField μ :=
  reciprocalConjugatedD_schur_baseChange ReciprocalFractionField μ

end LeanSF.CoefficientField

end

/-! ## ReciprocalFractionEigenvectors -/

section

/-! Actual inverse-scaled Schur eigenvectors of reciprocal D0, with exact geometric normalization semantics. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def reciprocalFractionSchurEigenvector {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction ReciprocalFractionField :=
  reciprocalFractionScale.symm (schur ReciprocalFractionField μ)

theorem reciprocalFractionSchurEigenvector_isHomogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (reciprocalFractionSchurEigenvector μ) n :=
  powerScaleEquiv_symm_isHomogeneous ReciprocalFractionField _ (schur_isHomogeneous ReciprocalFractionField μ)

theorem reciprocalFractionSchurEigenvector_ne_zero {n : ℕ} (μ : Nat.Partition n) :
    reciprocalFractionSchurEigenvector μ ≠ 0 := by
  intro h
  have hs := congrArg reciprocalFractionScale h
  have hz : schur ReciprocalFractionField μ = 0 := by
    simpa only [reciprocalFractionSchurEigenvector, AlgEquiv.apply_symm_apply, map_zero] using hs
  apply (schurBasis ReciprocalFractionField n).ne_zero μ
  apply Subtype.ext
  simpa only [schurBasis_coe, Submodule.coe_zero] using hz

theorem reciprocalFractionSchurEigenvector_eigen {n : ℕ} (μ : Nat.Partition n) :
    reciprocalFractionD 0 (reciprocalFractionSchurEigenvector μ) =
      algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
        (reciprocalParameterMap (partitionCandidatePolynomial μ)) • reciprocalFractionSchurEigenvector μ := by
  apply reciprocalFractionScale.injective
  rw [map_smul]
  change reciprocalFractionScale (reciprocalFractionD 0
    (reciprocalFractionScale.symm (schur ReciprocalFractionField μ))) =
    algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField
      (reciprocalParameterMap (partitionCandidatePolynomial μ)) •
        reciprocalFractionScale (reciprocalFractionScale.symm (schur ReciprocalFractionField μ))
  rw [← reciprocalFractionConjugatedD_conjugate, AlgEquiv.apply_symm_apply,
    reciprocalFractionConjugatedD_schur]

theorem oneAlphabet_reciprocalFractionSchurEigenvector {n : ℕ} (μ : Nat.Partition n) :
    oneAlphabet ReciprocalFractionField (reciprocalFractionSchurEigenvector μ) =
      geometricAlphabet ReciprocalFractionField reciprocalFractionQ (schur ReciprocalFractionField μ) := by
  exact (DFunLike.congr_fun
    (geometricAlphabet_eq_inverseScale ReciprocalFractionField reciprocalFractionQ
      one_sub_reciprocalFractionQ_pow_ne_zero) (schur ReciprocalFractionField μ)).symm

theorem oneAlphabet_reciprocalFractionSchurEigenvector_row (n : ℕ) :
    oneAlphabet ReciprocalFractionField (reciprocalFractionSchurEigenvector (Nat.Partition.indiscrete n)) =
      (∏ j ∈ Finset.range n, (1 - reciprocalFractionQ ^ (j + 1)))⁻¹ := by
  rw [oneAlphabet_reciprocalFractionSchurEigenvector, schur_indiscrete,
    geometricAlphabet_complete ReciprocalFractionField reciprocalFractionQ
      one_sub_reciprocalFractionQ_pow_ne_zero]

theorem oneAlphabet_reciprocalFractionSchurEigenvector_row_ne_zero (n : ℕ) :
    oneAlphabet ReciprocalFractionField
      (reciprocalFractionSchurEigenvector (Nat.Partition.indiscrete n)) ≠ 0 := by
  rw [oneAlphabet_reciprocalFractionSchurEigenvector, schur_indiscrete]
  exact geometricAlphabet_complete_ne_zero ReciprocalFractionField reciprocalFractionQ
    one_sub_reciprocalFractionQ_pow_ne_zero n

end LeanSF.CoefficientField

end

/-! ## ReciprocalGeometricNonvanishing -/

section

/-! Every actual inverse-scaled reciprocal Schur eigenvector has nonzero one-letter normalization. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem reciprocalFractionQ_ne_zero : reciprocalFractionQ ≠ 0 := by
  apply IsUnit.ne_zero
  exact (LaurentPolynomial.isUnit_T (-1) : IsUnit (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ)).map
    reciprocalFractionEmbedding.toRingHom

theorem reciprocalGeometricSchur_ne_zero {n : ℕ} (μ : Nat.Partition n) :
    geometricAlphabet ReciprocalFractionField reciprocalFractionQ (schur ReciprocalFractionField μ) ≠ 0 :=
  geometricAlphabet_schur_ne_zero ReciprocalFractionField reciprocalFractionQ reciprocalFractionQ_ne_zero
    one_sub_reciprocalFractionQ_pow_ne_zero μ

theorem oneAlphabet_reciprocalFractionSchurEigenvector_ne_zero {n : ℕ} (μ : Nat.Partition n) :
    oneAlphabet ReciprocalFractionField (reciprocalFractionSchurEigenvector μ) ≠ 0 := by
  rw [oneAlphabet_reciprocalFractionSchurEigenvector]
  exact reciprocalGeometricSchur_ne_zero μ

end LeanSF.CoefficientField

end

/-! ## ReciprocalFractionProjectors -/

section

/-! Actual reciprocal cleared projectors and normalization values extend to the Laurent fraction field. A nonzero geometric eigenvector yields a real Laurent basis witness. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def reciprocalFractionClearedProjection (n : ℕ) (μ : Nat.Partition n) :
    Module.End ReciprocalFractionField (SymmetricFunction ReciprocalFractionField) :=
  Polynomial.aeval (reciprocalFractionD 0)
    ((reciprocalClearedD0Polynomial n μ).map (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField))

theorem coefficientBaseChange_reciprocalClearedProjection (n : ℕ) (μ : Nat.Partition n)
    (f : SymmetricFunction (LaurentPolynomial ℚ)) :
    coefficientBaseChange (LaurentPolynomial ℚ) ReciprocalFractionField
      (reciprocalPolynomialClearedProjection n μ f) =
    reciprocalFractionClearedProjection n μ
      (coefficientBaseChange (LaurentPolynomial ℚ) ReciprocalFractionField f) := by
  simpa only [coefficientSemilinearMap_apply, coefficientBaseChange_apply,
    reciprocalPolynomialClearedProjection, reciprocalFractionClearedProjection] using
    semilinear_aeval_apply (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField)
      (coefficientSemilinearMap (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField))
      (reciprocalD 0) (reciprocalFractionD 0) (coefficientBaseChange_reciprocalD 0)
      (reciprocalClearedD0Polynomial n μ) f

noncomputable def reciprocalFractionClearedNormalization (n : ℕ) (μ : Nat.Partition n) :
    homogeneousSubmodule ReciprocalFractionField n →ₗ[ReciprocalFractionField] ReciprocalFractionField :=
  ((oneAlphabet ReciprocalFractionField).toLinearMap.comp (reciprocalFractionClearedProjection n μ)).comp
    (homogeneousSubmodule ReciprocalFractionField n).subtype

@[simp] theorem reciprocalFractionClearedNormalization_apply (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule ReciprocalFractionField n) :
    reciprocalFractionClearedNormalization n μ f =
      oneAlphabet ReciprocalFractionField (reciprocalFractionClearedProjection n μ f.val) := rfl

theorem reciprocalFractionEmbedding_clearedNormalization (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField (reciprocalClearedNormalization n μ f) =
      reciprocalFractionClearedNormalization n μ
        (homogeneousCoefficientMap (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField) n f) := by
  rw [reciprocalClearedNormalization_apply, reciprocalClearedProjection_coe,
    oneAlphabet_mapCoefficients, reciprocalFractionClearedNormalization_apply, homogeneousCoefficientMap_coe]
  rw [← coefficientBaseChange_apply, coefficientBaseChange_reciprocalClearedProjection]
  rfl

theorem reciprocalFractionClearedProjection_eigenvector (n : ℕ) (μ : Nat.Partition n) :
    reciprocalFractionClearedProjection n μ (reciprocalFractionSchurEigenvector μ) =
      algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField (reciprocalD0DifferenceProduct n μ) •
        reciprocalFractionSchurEigenvector μ := by
  rw [reciprocalFractionClearedProjection,
    Module.End.aeval_apply_of_mem_apply_eq_smul (reciprocalFractionSchurEigenvector_eigen μ)]
  congr 1
  simp only [reciprocalClearedD0Polynomial, reciprocalD0DifferenceProduct, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_prod, map_sub]

theorem reciprocalFractionClearedNormalization_eigenvector_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    reciprocalFractionClearedNormalization n μ
      ⟨reciprocalFractionSchurEigenvector μ, reciprocalFractionSchurEigenvector_isHomogeneous μ⟩ ≠ 0 := by
  rw [reciprocalFractionClearedNormalization_apply, reciprocalFractionClearedProjection_eigenvector,
    map_smul, smul_eq_mul]
  apply mul_ne_zero
  · intro hz
    apply reciprocalD0DifferenceProduct_ne_zero n μ
    exact (IsFractionRing.injective (LaurentPolynomial ℚ) ReciprocalFractionField)
      (hz.trans (map_zero _).symm)
  · exact oneAlphabet_reciprocalFractionSchurEigenvector_ne_zero μ

theorem reciprocalClearedNormalization_exists_completeBasis (n : ℕ) (μ : Nat.Partition n) :
    ∃ ν : Nat.Partition n,
      reciprocalClearedNormalization n μ (completeBasis (LaurentPolynomial ℚ) n ν) ≠ 0 := by
  apply exists_basis_witness_of_scalar_map (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField)
    (completeBasis ReciprocalFractionField n) (reciprocalFractionClearedNormalization n μ)
    (fun ν => reciprocalClearedNormalization n μ (completeBasis (LaurentPolynomial ℚ) n ν))
    (w := ⟨reciprocalFractionSchurEigenvector μ, reciprocalFractionSchurEigenvector_isHomogeneous μ⟩)
  · intro ν
    have hb : homogeneousCoefficientMap (algebraMap (LaurentPolynomial ℚ) ReciprocalFractionField) n
        (completeBasis (LaurentPolynomial ℚ) n ν) = completeBasis ReciprocalFractionField n ν := by
      apply Subtype.ext
      rw [homogeneousCoefficientMap_coe, completeBasis_eq_product, completeBasis_eq_product]
      exact coefficientBaseChange_completeProduct (LaurentPolynomial ℚ) ReciprocalFractionField ν
    rw [← hb]
    exact reciprocalFractionEmbedding_clearedNormalization n μ _
  · exact reciprocalFractionClearedNormalization_eigenvector_ne_zero n μ

end LeanSF.CoefficientField

end

