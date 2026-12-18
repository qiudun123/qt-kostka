module

public import SymmetricFunctions.FiniteMacdonaldDifference
public import SymmetricFunctions.ModifiedMacdonaldStar
public import SymmetricFunctions.HomogeneousHallTranspose
public import SymmetricFunctions.HomogeneousPolynomialSpecialization
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual parameter-dual modified Macdonald bases, their Hall transpose
and lower dominance flags, and genuine finite difference specialization for every alphabet. -/

public section

namespace LeanSF

open scoped Matrix

theorem posetTriangular_transpose_eigenvector_support {ι R : Type*}
    [Fintype ι] [PartialOrder ι] [CommRing R] [IsDomain R]
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : Function.Injective (fun i => A i i)) (v : ι → R) (μ : ι)
    (hv : A.transpose *ᵥ v = A μ μ • v) (ν : ι) (hν : v ν ≠ 0) : ν ≤ μ := by
  let reverseOrder : PartialOrder ι := {
    le := fun a b => b ≤ a
    lt := fun a b => b < a
    le_refl := fun _ => le_refl _
    le_trans := fun _ _ _ hab hbc => le_trans hbc hab
    le_antisymm := fun _ _ hab hba => le_antisymm hba hab
    lt_iff_le_not_ge := fun a b => @lt_iff_le_not_ge ι _ b a }
  exact @posetTriangular_eigenvector_support ι R _ reverseOrder _ _
    A.transpose (fun i j hij => hA j i hij) hd v μ hv ν hν

theorem posetTriangular_transpose_eigenvector_leading_ne_zero {ι R : Type*}
    [Fintype ι] [PartialOrder ι] [CommRing R] [IsDomain R]
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : Function.Injective (fun i => A i i)) (v : ι → R) (μ : ι)
    (hv : A.transpose *ᵥ v = A μ μ • v) (hv0 : v ≠ 0) : v μ ≠ 0 := by
  let reverseOrder : PartialOrder ι := {
    le := fun a b => b ≤ a
    lt := fun a b => b < a
    le_refl := fun _ => le_refl _
    le_trans := fun _ _ _ hab hbc => le_trans hbc hab
    le_antisymm := fun _ _ hab hba => le_antisymm hba hab
    lt_iff_le_not_ge := fun a b => @lt_iff_le_not_ge ι _ b a }
  exact @posetTriangular_eigenvector_leading_ne_zero ι R _ reverseOrder _ _
    A.transpose (fun i j hij => hA j i hij) hd v μ hv hv0

end LeanSF

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel
open scoped Matrix

theorem hallForm_parameterComplement (i : Fin 2) (f g : Symmetric) :
    hallForm RationalFunction (oneMinusParameter i f)
        (parameterCompleteCoordinates i.rev g) = starForm f g := by
  rw [starForm_eq_hallForm_M_omega, multiplyM_eq_parameter_complement i.rev]
  simp only [Fin.rev_rev]
  change hallForm RationalFunction (oneMinusParameter i f)
      (omega RationalFunction (oneMinusParameter i.rev g)) =
    hallForm RationalFunction
      (powerScaleEquiv RationalFunction (oneMinusParameterUnit i.rev) (oneMinusParameter i f))
      (omega RationalFunction g)
  rw [hallForm_powerScaleEquiv_adjoint, ← omega_powerScaleEquiv]
  rfl

noncomputable def parameterDualHomogeneous (i : Fin 2) (n : ℕ) :
    homogeneousSubmodule RationalFunction n ≃ₗ[RationalFunction]
      homogeneousSubmodule RationalFunction n :=
  (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i.rev) n).trans
    (homogeneousOmega RationalFunction n)

theorem parameterDualHomogeneous_coe (i : Fin 2) (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    (parameterDualHomogeneous i n f).val = parameterCompleteCoordinates i.rev f.val := by
  with_unfolding_all rfl

noncomputable def parameterDualMacdonaldBasis (i : Fin 2) (n : ℕ) :
    Module.Basis (Nat.Partition n) RationalFunction (homogeneousSubmodule RationalFunction n) :=
  (modifiedMacdonaldBasis n).map (parameterDualHomogeneous i n)

theorem parameterDualMacdonaldBasis_coe (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    (parameterDualMacdonaldBasis i n μ).val =
      parameterCompleteCoordinates i.rev (modifiedMacdonald μ) := by
  rw [parameterDualMacdonaldBasis, Module.Basis.map_apply, parameterDualHomogeneous_coe]
  rfl

theorem hallForm_scaled_modifiedMacdonald_parameterDual (i : Fin 2) (n : ℕ)
    (μ ν : Nat.Partition n) :
    hallForm RationalFunction (oneMinusParameter i (modifiedMacdonald μ))
      (parameterDualMacdonaldBasis i n ν).val =
        if μ = ν then modifiedMacdonaldStarNorm n μ else 0 := by
  rw [parameterDualMacdonaldBasis_coe, hallForm_parameterComplement,
    modifiedMacdonald_starForm_same_degree]

noncomputable def scaledD0 (i : Fin 2) (n : ℕ) :
    Module.End RationalFunction (homogeneousSubmodule RationalFunction n) :=
  (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n).toLinearMap.comp
    ((D0Homogeneous n).comp
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n).symm.toLinearMap)

theorem scaledD0_coe (i : Fin 2) (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (scaledD0 i n f).val = oneMinusParameter i (D0 (inverseOneMinusParameter i f.val)) := by
  change oneMinusParameter i (D0Homogeneous n
    ((homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n).symm f)).val = _
  rw [D0Homogeneous_eq_D0]
  rfl

theorem scaledD0_adjoint_parameterDualMacdonald (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (f : homogeneousSubmodule RationalFunction n) :
    hallForm RationalFunction (scaledD0 i n f).val (parameterDualMacdonaldBasis i n μ).val =
      partitionCandidateEigenvalue μ *
        hallForm RationalFunction f.val (parameterDualMacdonaldBasis i n μ).val := by
  rw [scaledD0_coe, parameterDualMacdonaldBasis_coe, hallForm_parameterComplement,
    D0_star_adjoint, modifiedMacdonald_eigenvalue, map_smul, smul_eq_mul]
  congr 1
  have h := hallForm_parameterComplement i (inverseOneMinusParameter i f.val) (modifiedMacdonald μ)
  change hallForm RationalFunction ((oneMinusParameter i) ((oneMinusParameter i).symm f.val)) _ = _ at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem hallTranspose_scaledD0_parameterDualMacdonald (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) :
    hallTransposeEnd RationalFunction n (scaledD0 i n) (parameterDualMacdonaldBasis i n μ) =
      partitionCandidateEigenvalue μ • parameterDualMacdonaldBasis i n μ := by
  apply (monomialBasis RationalFunction n).repr.injective
  ext ν
  rw [← dualBasisPairing_left (completeBasis RationalFunction n)
    (monomialBasis RationalFunction n) (homogeneousHallForm RationalFunction n)
    (homogeneousHallForm_complete_monomial RationalFunction n)]
  rw [homogeneousHallForm_apply, ← hallTransposeEnd_adjoint,
    scaledD0_adjoint_parameterDualMacdonald]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  exact dualBasisPairing_left (completeBasis RationalFunction n)
    (monomialBasis RationalFunction n) (homogeneousHallForm RationalFunction n)
    (homogeneousHallForm_complete_monomial RationalFunction n) ν
    (parameterDualMacdonaldBasis i n μ)

theorem scaledD0_completeBasis_repr (i : Fin 2) (n : ℕ) (μ ν : Nat.Partition n) :
    (completeBasis RationalFunction n).repr (scaledD0 i n (completeBasis RationalFunction n ν)) μ =
      macdonaldDParameterMatrix i 0 n μ ν := by
  change (completeBasis RationalFunction n).repr
    (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n
      (D0Homogeneous n
        ((homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n).symm
          (completeBasis RationalFunction n ν)))) μ = _
  rw [macdonaldDParameterMatrix, LinearMap.toMatrix_apply, parameterCompleteBasis_repr,
    D0Homogeneous_eq_macdonaldDHomogeneous]
  rfl

theorem hallTranspose_scaledD0_toMatrix (i : Fin 2) (n : ℕ) :
    LinearMap.toMatrix (monomialBasis RationalFunction n) (monomialBasis RationalFunction n)
      (hallTransposeEnd RationalFunction n (scaledD0 i n)) =
      (macdonaldDParameterMatrix i 0 n).transpose := by
  classical
  ext ν μ
  rw [LinearMap.toMatrix_apply]
  change (monomialBasis RationalFunction n).repr
    (dualBasisTranspose (completeBasis RationalFunction n) (monomialBasis RationalFunction n)
      (scaledD0 i n) (monomialBasis RationalFunction n μ)) ν = _
  rw [dualBasisTranspose_basis_repr, scaledD0_completeBasis_repr]
  rfl

theorem hallTranspose_scaledD0_monomial_coordinates (i : Fin 2) (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    (macdonaldDParameterMatrix i 0 n).transpose *ᵥ
        (fun ν => (monomialBasis RationalFunction n).repr f ν) =
      (fun ν => (monomialBasis RationalFunction n).repr
        (hallTransposeEnd RationalFunction n (scaledD0 i n) f) ν) := by
  rw [← hallTranspose_scaledD0_toMatrix]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _

theorem parameterD0_diagonal_injective (i : Fin 2) (n : ℕ) :
    Function.Injective (fun μ : Nat.Partition n => macdonaldDParameterMatrix i 0 n μ μ) := by
  fin_cases i
  · exact macdonaldDParameterMatrix_zero_diagonal_injective n
  · exact macdonaldDParameterMatrix_one_diagonal_injective n

theorem hallTranspose_scaledD0_eigenvector_support (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (f : homogeneousSubmodule RationalFunction n)
    (hf : hallTransposeEnd RationalFunction n (scaledD0 i n) f =
      macdonaldDParameterMatrix i 0 n μ μ • f)
    (ν : Nat.Partition n) (hν : (monomialBasis RationalFunction n).repr f ν ≠ 0) :
    partitionDominanceLE ν μ := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction :=
    macdonaldDParameterMatrix i 0 n
  have hA : ∀ a b, A a b ≠ 0 → b ≤ a := fun a b hab =>
    macdonaldDParameterMatrix_dominance i n a b hab
  have hd : Function.Injective (fun a => A a a) := parameterD0_diagonal_injective i n
  have he := hallTranspose_scaledD0_monomial_coordinates i n f
  rw [hf] at he
  have he' : A.transpose *ᵥ (fun ν => (monomialBasis RationalFunction n).repr f ν) =
      A μ μ • (fun ν => (monomialBasis RationalFunction n).repr f ν) := by
    apply he.trans
    funext ξ
    exact congrArg (fun v : Nat.Partition n →₀ RationalFunction => v ξ)
      (map_smul (monomialBasis RationalFunction n).repr (macdonaldDParameterMatrix i 0 n μ μ) f)
  with_unfolding_all
    exact posetTriangular_transpose_eigenvector_support A hA hd
      (fun ξ => (monomialBasis RationalFunction n).repr f ξ) μ he' ν hν

theorem hallTranspose_scaledD0_eigenvector_leading_ne_zero (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (f : homogeneousSubmodule RationalFunction n)
    (hf : hallTransposeEnd RationalFunction n (scaledD0 i n) f =
      macdonaldDParameterMatrix i 0 n μ μ • f) (hf0 : f ≠ 0) :
    (monomialBasis RationalFunction n).repr f μ ≠ 0 := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  let A : Matrix (Nat.Partition n) (Nat.Partition n) RationalFunction :=
    macdonaldDParameterMatrix i 0 n
  have hA : ∀ a b, A a b ≠ 0 → b ≤ a := fun a b hab =>
    macdonaldDParameterMatrix_dominance i n a b hab
  have hd : Function.Injective (fun a => A a a) := parameterD0_diagonal_injective i n
  have he := hallTranspose_scaledD0_monomial_coordinates i n f
  rw [hf] at he
  have he' : A.transpose *ᵥ (fun ν => (monomialBasis RationalFunction n).repr f ν) =
      A μ μ • (fun ν => (monomialBasis RationalFunction n).repr f ν) := by
    apply he.trans
    funext ξ
    exact congrArg (fun v : Nat.Partition n →₀ RationalFunction => v ξ)
      (map_smul (monomialBasis RationalFunction n).repr (macdonaldDParameterMatrix i 0 n μ μ) f)
  have hv0 : (fun ν => (monomialBasis RationalFunction n).repr f ν) ≠ 0 := by
    intro hz
    apply hf0
    apply (monomialBasis RationalFunction n).repr.injective
    rw [map_zero]
    ext ν
    exact congrFun hz ν
  with_unfolding_all
    exact posetTriangular_transpose_eigenvector_leading_ne_zero A hA hd
      (fun ξ => (monomialBasis RationalFunction n).repr f ξ) μ he' hv0

theorem parameterDualMacdonald_q_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 0 n μ) ν ≠ 0) :
    partitionDominanceLE ν μ := by
  apply hallTranspose_scaledD0_eigenvector_support 0 n μ _ _ ν hν
  rw [macdonaldDParameterMatrix_zero_diagonal]
  exact hallTranspose_scaledD0_parameterDualMacdonald 0 n μ

theorem parameterDualMacdonald_q_leading_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 0 n μ) μ ≠ 0 := by
  apply hallTranspose_scaledD0_eigenvector_leading_ne_zero 0 n μ _ _
    ((parameterDualMacdonaldBasis 0 n).ne_zero μ)
  rw [macdonaldDParameterMatrix_zero_diagonal]
  exact hallTranspose_scaledD0_parameterDualMacdonald 0 n μ

theorem parameterDualMacdonald_t_support (n : ℕ) (μ ν : Nat.Partition n)
    (hν : (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 1 n μ) ν ≠ 0) :
    partitionDominanceLE ν μ.conjugate := by
  apply hallTranspose_scaledD0_eigenvector_support 1 n μ.conjugate _ _ ν hν
  rw [macdonaldDParameterMatrix_one_diagonal, Nat.Partition.conjugate_conjugate]
  exact hallTranspose_scaledD0_parameterDualMacdonald 1 n μ

theorem parameterDualMacdonald_t_leading_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 1 n μ) μ.conjugate ≠ 0 := by
  apply hallTranspose_scaledD0_eigenvector_leading_ne_zero 1 n μ.conjugate _ _
    ((parameterDualMacdonaldBasis 1 n).ne_zero μ)
  rw [macdonaldDParameterMatrix_one_diagonal, Nat.Partition.conjugate_conjugate]
  exact hallTranspose_scaledD0_parameterDualMacdonald 1 n μ

theorem finiteMacdonaldDifference_homogeneous (i : Fin 2) (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    finiteMacdonaldDifference (Fin N) i (homogeneousPolynomialSpecialize RationalFunction N n f) =
      MvPolynomial.aeval (independentNode RationalFunction)
        (homogeneousPolynomialSpecialize RationalFunction N n
          (hallTransposeEnd RationalFunction n (scaledD0 i n) f)) := by
  let L := (finiteMacdonaldDifference (Fin N) i).comp
    (homogeneousPolynomialSpecialize RationalFunction N n)
  let T := (MvPolynomial.aeval (independentNode RationalFunction) :
      MvPolynomial (Fin N) RationalFunction →ₐ[RationalFunction] IndependentVariableField (Fin N)).toLinearMap
  let U := T.comp ((homogeneousPolynomialSpecialize RationalFunction N n).comp
    (hallTransposeEnd RationalFunction n (scaledD0 i n)))
  have h : L = U := by
    apply (monomialBasis RationalFunction n).ext
    intro μ
    change finiteMacdonaldDifference (Fin N) i
      (homogeneousPolynomialSpecialize RationalFunction N n (monomialBasis RationalFunction n μ)) = _
    rw [homogeneousPolynomialSpecialize_monomialBasis]
    change _ = T (homogeneousPolynomialSpecialize RationalFunction N n
      (hallTransposeEnd RationalFunction n (scaledD0 i n) (monomialBasis RationalFunction n μ)))
    rw [hallTransposeEnd_monomialBasis]
    simpa only [map_sum, map_smul, scaledD0_completeBasis_repr,
      homogeneousPolynomialSpecialize_monomialBasis, T, AlgHom.toLinearMap_apply,
      Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
      using finiteMacdonaldDifference_msymm (Fin N) i μ
  exact DFunLike.congr_fun h f

theorem finiteMacdonaldDifference_parameterDualMacdonald (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) :
    finiteMacdonaldDifference (Fin N) i
        (homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis i n μ)) =
      algebraMap RationalFunction (IndependentVariableField (Fin N)) (partitionCandidateEigenvalue μ) *
        MvPolynomial.aeval (independentNode RationalFunction)
          (homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis i n μ)) := by
  rw [finiteMacdonaldDifference_homogeneous, hallTranspose_scaledD0_parameterDualMacdonald]
  simp only [map_smul, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]

noncomputable def partitionFiniteSym (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) : Sym (Fin N) n :=
  (partitionRowSym μ).map (Fin.castLE hμ)

theorem partitionFiniteSym_shape (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) : Nat.Partition.ofSym (partitionFiniteSym N μ hμ) = μ := by
  rw [partitionFiniteSym, partition_ofSym_map_injective, partitionRowSym_shape]
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin N => k.val) hij

theorem homogeneousPolynomialSpecialize_coeff_shape (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    (homogeneousPolynomialSpecialize RationalFunction N n f).coeff
        (partitionFiniteSym N μ hμ).val.toFinsupp =
      (monomialBasis RationalFunction n).repr f μ := by
  classical
  have h := congrArg (fun g : homogeneousSubmodule RationalFunction n =>
    (homogeneousPolynomialSpecialize RationalFunction N n g).coeff
      (partitionFiniteSym N μ hμ).val.toFinsupp) ((monomialBasis RationalFunction n).sum_repr f)
  simpa only [map_sum, map_smul, homogeneousPolynomialSpecialize_monomialBasis,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_msymm_of_sym,
    partitionFiniteSym_shape, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h.symm

theorem finite_parameterDualMacdonald_q_ne_zero (N n : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ) ≠ 0 := by
  intro hz
  apply parameterDualMacdonald_q_leading_ne_zero n μ
  rw [← homogeneousPolynomialSpecialize_coeff_shape N n _ μ hμ, hz]
  rfl

theorem homogeneousSpecialize_hallTranspose_kernel (i : Fin 2) (N n : ℕ) :
    LinearMap.ker (homogeneousSpecialize RationalFunction N n) ≤
      LinearMap.ker ((homogeneousSpecialize RationalFunction N n).comp
        (hallTransposeEnd RationalFunction n (scaledD0 i n))) := by
  intro f hf
  have hS := LinearMap.mem_ker.mp hf
  have hP : homogeneousPolynomialSpecialize RationalFunction N n f = 0 :=
    congrArg (fun g : finiteHomogeneousSubmodule RationalFunction N n => g.val.val) hS
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  apply Subtype.ext
  change homogeneousPolynomialSpecialize RationalFunction N n
      (hallTransposeEnd RationalFunction n (scaledD0 i n) f) = 0
  apply independentNode_aeval_injective
  rw [← finiteMacdonaldDifference_homogeneous, hP, map_zero, map_zero]

end LeanSF.CoefficientField
