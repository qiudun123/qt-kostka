module

public import SymmetricFunctions.FiniteSchurDifference
public import SymmetricFunctions.ReciprocalParameters
public import SymmetricFunctions.PolynomialConjugatedModes
public import SymmetricFunctions.ReciprocalCoefficientLifts
public import SymmetricFunctions.PolynomialConjugatedMatrices
public import SymmetricFunctions.PolynomialFiniteClearing
public import SymmetricFunctions.HomogeneousHallTranspose
public import SymmetricFunctions.HomogeneousPolynomialSpecialization
public import SymmetricFunctions.ClearedDifferenceLinear
public import SymmetricFunctions.PolynomialDifferenceWeights

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## ReciprocalSchurDifference -/

section

/-! Actual reciprocal finite Schur difference eigenvalues equal the already-separated Laurent row spectrum and polynomial D0 labels. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

theorem reciprocalSchurDifferenceEigenvalue {n : ℕ} (μ : Nat.Partition n) (N : ℕ) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ N +
      (1 - LaurentPolynomial.T 1) * LaurentPolynomial.T 1 ^ (N - 1) *
        (∑ j : Fin N, LaurentPolynomial.T (-1) ^ partitionAlternantExponent μ N j) =
      laurentRowSpectrum ℚ μ N := by
  simp only [LaurentPolynomial.T_pow, mul_one, mul_neg_one, laurentRowSpectrum]
  congr 1
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← LaurentPolynomial.T_add]
  congr 1
  have hj := j.isLt
  simp only [partitionAlternantExponent, partitionSpectralExponent, Fin.rev, Fin.val_mk, Nat.cast_add]
  omega

theorem reciprocal_clearedDifferenceAction_finiteSchur {n N : ℕ} (μ : Nat.Partition n)
    (hN : partitionLength μ ≤ N) :
    clearedDifferenceAction (LaurentPolynomial ℚ) Finset.univ
      (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1) (finiteSchur (LaurentPolynomial ℚ) N μ) =
      MvPolynomial.C (laurentRowSpectrum ℚ μ N) *
        (commonDifferenceDenominator Finset.univ
          (MvPolynomial.X : Fin N → MvPolynomial (Fin N) (LaurentPolynomial ℚ)) *
          finiteSchur (LaurentPolynomial ℚ) N μ) := by
  have hab : (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  rw [clearedDifferenceAction_finiteSchur (LaurentPolynomial ℚ) μ hN _ _ hab,
    reciprocalSchurDifferenceEigenvalue]

theorem reciprocal_clearedDifferenceAction_finiteSchur_candidate {n N : ℕ} (μ : Nat.Partition n)
    (hN : partitionLength μ ≤ N) :
    clearedDifferenceAction (LaurentPolynomial ℚ) Finset.univ
      (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1) (finiteSchur (LaurentPolynomial ℚ) N μ) =
      MvPolynomial.C (reciprocalParameterMap (partitionCandidatePolynomial μ)) *
        (commonDifferenceDenominator Finset.univ
          (MvPolynomial.X : Fin N → MvPolynomial (Fin N) (LaurentPolynomial ℚ)) *
          finiteSchur (LaurentPolynomial ℚ) N μ) := by
  rw [reciprocal_clearedDifferenceAction_finiteSchur μ hN,
    reciprocalParameterMap_partition_row μ N hN]

end LeanSF.CoefficientField

end

/-! ## ReciprocalConjugatedModes -/

section

/-! Actual scaled-kernel conjugated modes on the entire Laurent symmetric-function space, without inverting 1-T^r. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def reciprocalConjugatedD (i : Fin 2) (k : ℤ) :
    Module.End (LaurentPolynomial ℚ) (SymmetricFunction (LaurentPolynomial ℚ)) :=
  scaledKernelVertex (LaurentPolynomial ℚ)
    (fun j => reciprocalParameterMap (oneMinusParameterPolynomial i j))
    (fun j => reciprocalParameterMap (oneMinusParameterPolynomial i.rev j)) k

theorem reciprocalParameterMap_parameterConjugatedD (i : Fin 2) (k : ℤ)
    (f : SymmetricFunction ParameterPolynomial) :
    mapCoefficients reciprocalParameterMap.toRingHom (parameterConjugatedD i k f) =
      reciprocalConjugatedD i k (mapCoefficients reciprocalParameterMap.toRingHom f) := by
  let : Algebra ParameterPolynomial (LaurentPolynomial ℚ) := reciprocalParameterMap.toRingHom.toAlgebra
  exact coefficientBaseChange_scaledKernelVertex ParameterPolynomial (LaurentPolynomial ℚ)
    (oneMinusParameterPolynomial i) (oneMinusParameterPolynomial i.rev) k f

theorem reciprocalConjugatedD_isHomogeneous (i : Fin 2) (k : ℤ)
    {f : SymmetricFunction (LaurentPolynomial ℚ)} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (reciprocalConjugatedD i k f) ((n : ℤ) + k).toNat := by
  obtain ⟨g, hg⟩ := reciprocalHomogeneousCoefficientMap_surjective n ⟨f, hf⟩
  have hgf : mapCoefficients reciprocalParameterMap.toRingHom g.val = f := congrArg Subtype.val hg
  rw [← hgf, ← reciprocalParameterMap_parameterConjugatedD]
  exact mapCoefficients_isHomogeneous reciprocalParameterMap.toRingHom
    (parameterConjugatedD_isHomogeneous i k g.property)

theorem reciprocalConjugatedD_eq_zero_of_degree_lt (i : Fin 2) (k : ℤ)
    {f : SymmetricFunction (LaurentPolynomial ℚ)} {n : ℕ} (hf : IsHomogeneous f n)
    (hnk : (n : ℤ) + k < 0) : reciprocalConjugatedD i k f = 0 := by
  obtain ⟨g, hg⟩ := reciprocalHomogeneousCoefficientMap_surjective n ⟨f, hf⟩
  have hgf : mapCoefficients reciprocalParameterMap.toRingHom g.val = f := congrArg Subtype.val hg
  rw [← hgf, ← reciprocalParameterMap_parameterConjugatedD,
    parameterConjugatedD_eq_zero_of_degree_lt i k g.property hnk, map_zero]

noncomputable def homogeneousReciprocalConjugatedD (i : Fin 2) (k : ℤ) (n : ℕ) :
    homogeneousSubmodule (LaurentPolynomial ℚ) n →ₗ[LaurentPolynomial ℚ]
      homogeneousSubmodule (LaurentPolynomial ℚ) ((n : ℤ) + k).toNat where
  toFun f := ⟨reciprocalConjugatedD i k f.val, reciprocalConjugatedD_isHomogeneous i k f.property⟩
  map_add' f g := Subtype.ext ((reciprocalConjugatedD i k).map_add f.val g.val)
  map_smul' r f := Subtype.ext ((reciprocalConjugatedD i k).map_smul r f.val)

@[simp] theorem homogeneousReciprocalConjugatedD_coe (i : Fin 2) (k : ℤ) (n : ℕ)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    (homogeneousReciprocalConjugatedD i k n f).val = reciprocalConjugatedD i k f.val := rfl

end LeanSF.CoefficientField

end

/-! ## ReciprocalConjugatedMatrices -/

section

/-! Actual ordinary-complete matrices of the Laurent scaled-kernel modes are the legitimate specializations of the polynomial matrices. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def reciprocalConjugatedDMatrix (i : Fin 2) (k : ℤ) (n : ℕ) :
    Matrix (Nat.Partition ((n : ℤ) + k).toNat) (Nat.Partition n) (LaurentPolynomial ℚ) :=
  LinearMap.toMatrix (completeBasis (LaurentPolynomial ℚ) n)
    (completeBasis (LaurentPolynomial ℚ) ((n : ℤ) + k).toNat) (homogeneousReciprocalConjugatedD i k n)

theorem reciprocalConjugatedDMatrix_apply_eq_coeff (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    reciprocalConjugatedDMatrix i k n μ ν =
      (omega (LaurentPolynomial ℚ)
        (reciprocalConjugatedD i k (completeProduct (LaurentPolynomial ℚ) ν))).coeff
        (partitionExponent μ) := by
  rw [reciprocalConjugatedDMatrix, LinearMap.toMatrix_apply, completeBasis_repr_eq_coeff,
    homogeneousReciprocalConjugatedD_coe, completeBasis_eq_product]

theorem reciprocalParameterMap_parameterConjugatedDMatrix (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    reciprocalParameterMap.toRingHom (parameterConjugatedDMatrix i k n μ ν) =
      reciprocalConjugatedDMatrix i k n μ ν := by
  let : Algebra ParameterPolynomial (LaurentPolynomial ℚ) := reciprocalParameterMap.toRingHom.toAlgebra
  rw [parameterConjugatedDMatrix_apply_eq_coeff, reciprocalConjugatedDMatrix_apply_eq_coeff]
  have h := congrArg (fun p : SymmetricFunction (LaurentPolynomial ℚ) => p.coeff (partitionExponent μ))
    (coefficientBaseChange_omega ParameterPolynomial (LaurentPolynomial ℚ)
      (parameterConjugatedD i k (completeProduct ParameterPolynomial ν)))
  have hm : coefficientBaseChange ParameterPolynomial (LaurentPolynomial ℚ)
      (parameterConjugatedD i k (completeProduct ParameterPolynomial ν)) =
      reciprocalConjugatedD i k (coefficientBaseChange ParameterPolynomial (LaurentPolynomial ℚ)
        (completeProduct ParameterPolynomial ν)) :=
    reciprocalParameterMap_parameterConjugatedD i k (completeProduct ParameterPolynomial ν)
  rw [hm, coefficientBaseChange_completeProduct] at h
  exact h

end LeanSF.CoefficientField

end

/-! ## ReciprocalFiniteClearing -/

section

/-! Actual reciprocal Laurent complete matrices satisfy the legitimate finite-variable clearing identity for every alphabet and degree. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

theorem reciprocalConjugatedDMatrix_cleared (σ : Type*) [Fintype σ] [DecidableEq σ]
    (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    commonDifferenceDenominator Finset.univ
        (MvPolynomial.X : σ → MvPolynomial σ (LaurentPolynomial ℚ)) *
      (∑ ν : Nat.Partition n, MvPolynomial.C (reciprocalConjugatedDMatrix i 0 n μ ν) *
        MvPolynomial.msymm σ (LaurentPolynomial ℚ) ν) =
    clearedDifferenceAction (LaurentPolynomial ℚ) (Finset.univ : Finset σ)
      (reciprocalParameterMap.toRingHom (MvPolynomial.X i))
      (reciprocalParameterMap.toRingHom (MvPolynomial.X i.rev))
      (MvPolynomial.msymm σ (LaurentPolynomial ℚ) μ) := by
  have h := congrArg (MvPolynomial.map reciprocalParameterMap.toRingHom)
    (parameterConjugatedDMatrix_cleared σ i μ)
  simpa only [map_mul, map_sum, MvPolynomial.map_C, map_commonDifferenceDenominator_X,
    reciprocalParameterMap_parameterConjugatedDMatrix, map_msymm, map_clearedDifferenceAction] using h

theorem reciprocalQConjugatedDMatrix_cleared (σ : Type*) [Fintype σ] [DecidableEq σ]
    {n : ℕ} (μ : Nat.Partition n) :
    commonDifferenceDenominator Finset.univ
        (MvPolynomial.X : σ → MvPolynomial σ (LaurentPolynomial ℚ)) *
      (∑ ν : Nat.Partition n, MvPolynomial.C (reciprocalConjugatedDMatrix 0 0 n μ ν) *
        MvPolynomial.msymm σ (LaurentPolynomial ℚ) ν) =
    clearedDifferenceAction (LaurentPolynomial ℚ) (Finset.univ : Finset σ)
      (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1)
      (MvPolynomial.msymm σ (LaurentPolynomial ℚ) μ) := by
  have hrev : (0 : Fin 2).rev = 1 := rfl
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, reciprocalParameterMap_X_zero,
    hrev, reciprocalParameterMap_X_one] using reciprocalConjugatedDMatrix_cleared σ 0 μ

end LeanSF.CoefficientField

end

/-! ## ReciprocalHallTranspose -/

section

/-! The actual stable Hall transpose of the reciprocal scaled-kernel zero mode has the finite cleared action and genuine Schur eigenvectors. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

noncomputable def reciprocalHallTranspose (n : ℕ) :
    Module.End (LaurentPolynomial ℚ) (homogeneousSubmodule (LaurentPolynomial ℚ) n) :=
  hallTransposeEnd (LaurentPolynomial ℚ) n (homogeneousReciprocalConjugatedD 0 0 n)

theorem reciprocalHallTranspose_monomialBasis (n : ℕ) (μ : Nat.Partition n) :
    reciprocalHallTranspose n (monomialBasis (LaurentPolynomial ℚ) n μ) =
      ∑ ν : Nat.Partition n, reciprocalConjugatedDMatrix 0 0 n μ ν •
        monomialBasis (LaurentPolynomial ℚ) n ν := by
  simp only [reciprocalHallTranspose, hallTransposeEnd_monomialBasis,
    completeBasis_repr_eq_coeff, reciprocalConjugatedDMatrix_apply_eq_coeff]
  apply Finset.sum_congr rfl
  intro ν _
  congr 1
  change (omega (LaurentPolynomial ℚ)
    (reciprocalConjugatedD 0 0 (completeBasis (LaurentPolynomial ℚ) n ν).val)).coeff
      (partitionExponent μ) = _
  rw [completeBasis_eq_product]

theorem reciprocalHallTranspose_adjoint (n : ℕ)
    (f g : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    hallForm (LaurentPolynomial ℚ) (homogeneousReciprocalConjugatedD 0 0 n f).val g.val =
      hallForm (LaurentPolynomial ℚ) f.val (reciprocalHallTranspose n g).val :=
  by
    simpa only [reciprocalHallTranspose] using
      hallTransposeEnd_adjoint (LaurentPolynomial ℚ) n (homogeneousReciprocalConjugatedD 0 0 n) f g

theorem reciprocalHallTranspose_cleared (N n : ℕ)
    (f : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    commonDifferenceDenominator Finset.univ
        (MvPolynomial.X : Fin N → MvPolynomial (Fin N) (LaurentPolynomial ℚ)) *
      homogeneousPolynomialSpecialize (LaurentPolynomial ℚ) N n (reciprocalHallTranspose n f) =
    clearedDifferenceAction (LaurentPolynomial ℚ) Finset.univ
      (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1)
      (homogeneousPolynomialSpecialize (LaurentPolynomial ℚ) N n f) := by
  let S := homogeneousPolynomialSpecialize (LaurentPolynomial ℚ) N n
  let D := commonDifferenceDenominator Finset.univ
    (MvPolynomial.X : Fin N → MvPolynomial (Fin N) (LaurentPolynomial ℚ))
  have h : (LinearMap.mulLeft (LaurentPolynomial ℚ) D).comp (S.comp (reciprocalHallTranspose n)) =
      (clearedDifferenceLinear (LaurentPolynomial ℚ) Finset.univ
        (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1)).comp S := by
    apply (monomialBasis (LaurentPolynomial ℚ) n).ext
    intro μ
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, clearedDifferenceLinear_apply]
    rw [reciprocalHallTranspose_monomialBasis]
    simp only [map_sum, map_smul, S, homogeneousPolynomialSpecialize_monomialBasis,
      MvPolynomial.smul_eq_C_mul]
    exact reciprocalQConjugatedDMatrix_cleared (Fin N) μ
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, S, D,
    clearedDifferenceLinear_apply] using DFunLike.congr_fun h f

theorem reciprocalHallTranspose_schurBasis (n : ℕ) (μ : Nat.Partition n) :
    reciprocalHallTranspose n (schurBasis (LaurentPolynomial ℚ) n μ) =
      reciprocalParameterMap (partitionCandidatePolynomial μ) • schurBasis (LaurentPolynomial ℚ) n μ := by
  apply homogeneousPolynomialSpecialize_injective (LaurentPolynomial ℚ) (N := n) le_rfl
  apply mul_left_cancel₀ (polynomial_commonDifferenceDenominator_ne_zero (LaurentPolynomial ℚ)
    (Finset.univ : Finset (Fin n)))
  rw [reciprocalHallTranspose_cleared, homogeneousPolynomialSpecialize_schurBasis,
    reciprocal_clearedDifferenceAction_finiteSchur_candidate μ (partitionLength_le_degree μ),
    map_smul, homogeneousPolynomialSpecialize_schurBasis, MvPolynomial.smul_eq_C_mul]
  ring

end LeanSF.CoefficientField

end

/-! ## ReciprocalSchurAction -/

section

/-! Genuine stable Schur eigenaction of the Laurent reciprocal scaled-kernel zero mode, proved through the actual Hall transpose. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem homogeneousReciprocalConjugatedD_schurBasis (n : ℕ) (μ : Nat.Partition n) :
    homogeneousReciprocalConjugatedD 0 0 n (schurBasis (LaurentPolynomial ℚ) n μ) =
      reciprocalParameterMap (partitionCandidatePolynomial μ) • schurBasis (LaurentPolynomial ℚ) n μ :=
  schur_eigenaction_of_hallTranspose (LaurentPolynomial ℚ) n (homogeneousReciprocalConjugatedD 0 0 n)
    (fun ν => reciprocalParameterMap (partitionCandidatePolynomial ν)) (reciprocalHallTranspose_schurBasis n) μ

theorem reciprocalConjugatedD_zero_schur {n : ℕ} (μ : Nat.Partition n) :
    reciprocalConjugatedD 0 0 (schur (LaurentPolynomial ℚ) μ) =
      reciprocalParameterMap (partitionCandidatePolynomial μ) • schur (LaurentPolynomial ℚ) μ := by
  have h := congrArg Subtype.val (homogeneousReciprocalConjugatedD_schurBasis n μ)
  simpa only [homogeneousReciprocalConjugatedD_coe, Submodule.coe_smul, schurBasis_coe] using h

theorem homogeneousReciprocalConjugatedD_eq_hallTranspose (n : ℕ) :
    homogeneousReciprocalConjugatedD 0 0 n = reciprocalHallTranspose n := by
  apply (schurBasis (LaurentPolynomial ℚ) n).ext
  intro μ
  rw [homogeneousReciprocalConjugatedD_schurBasis, reciprocalHallTranspose_schurBasis]

theorem homogeneousReciprocalConjugatedD_hall_selfAdjoint (n : ℕ)
    (f g : homogeneousSubmodule (LaurentPolynomial ℚ) n) :
    hallForm (LaurentPolynomial ℚ) (homogeneousReciprocalConjugatedD 0 0 n f).val g.val =
      hallForm (LaurentPolynomial ℚ) f.val (homogeneousReciprocalConjugatedD 0 0 n g).val := by
  rw [reciprocalHallTranspose_adjoint, homogeneousReciprocalConjugatedD_eq_hallTranspose]

end LeanSF.CoefficientField

end

