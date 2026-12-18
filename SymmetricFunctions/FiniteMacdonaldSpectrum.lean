module

public import SymmetricFunctions.ParameterDualMacdonald
public import Mathlib.Algebra.Module.Torsion.Field
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual finite Macdonald spectrum for every alphabet: the real finite difference
operator, short-partition eigenbasis and uniqueness, and the full-column difference identity. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel
open scoped Matrix

theorem finiteHomogeneous_aeval_injective (N n : ℕ) :
    Function.Injective (fun P : finiteHomogeneousSubmodule RationalFunction N n =>
      MvPolynomial.aeval (independentNode RationalFunction) P.val.val) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  exact independentNode_aeval_injective h

noncomputable def finiteD0Value (i : Fin 2) (N n : ℕ)
    (P : finiteHomogeneousSubmodule RationalFunction N n) :
    finiteHomogeneousSubmodule RationalFunction N n :=
  homogeneousSpecialize RationalFunction N n
    (hallTransposeEnd RationalFunction n (scaledD0 i n)
      (Classical.choose (homogeneousSpecialize_surjective RationalFunction N n P)))

theorem finiteD0Value_aeval (i : Fin 2) (N n : ℕ)
    (P : finiteHomogeneousSubmodule RationalFunction N n) :
    MvPolynomial.aeval (independentNode RationalFunction) (finiteD0Value i N n P).val.val =
      finiteMacdonaldDifference (Fin N) i P.val.val := by
  change MvPolynomial.aeval (independentNode RationalFunction)
    (homogeneousPolynomialSpecialize RationalFunction N n
      (hallTransposeEnd RationalFunction n (scaledD0 i n)
        (Classical.choose (homogeneousSpecialize_surjective RationalFunction N n P)))) = _
  rw [← finiteMacdonaldDifference_homogeneous]
  exact congrArg (finiteMacdonaldDifference (Fin N) i)
    (congrArg (fun Q : finiteHomogeneousSubmodule RationalFunction N n => Q.val.val)
      (Classical.choose_spec (homogeneousSpecialize_surjective RationalFunction N n P)))

noncomputable def finiteD0Homogeneous (i : Fin 2) (N n : ℕ) :
    Module.End RationalFunction (finiteHomogeneousSubmodule RationalFunction N n) where
  toFun := finiteD0Value i N n
  map_add' P Q := by
    apply finiteHomogeneous_aeval_injective N n
    change MvPolynomial.aeval (independentNode RationalFunction) (finiteD0Value i N n (P + Q)).val.val =
      MvPolynomial.aeval (independentNode RationalFunction)
        ((finiteD0Value i N n P).val.val + (finiteD0Value i N n Q).val.val)
    rw [finiteD0Value_aeval, map_add, finiteD0Value_aeval, finiteD0Value_aeval]
    exact map_add (finiteMacdonaldDifference (Fin N) i) _ _
  map_smul' c P := by
    apply finiteHomogeneous_aeval_injective N n
    change MvPolynomial.aeval (independentNode RationalFunction) (finiteD0Value i N n (c • P)).val.val =
      MvPolynomial.aeval (independentNode RationalFunction) (c • (finiteD0Value i N n P).val.val)
    rw [finiteD0Value_aeval, map_smul, finiteD0Value_aeval]
    exact map_smul (finiteMacdonaldDifference (Fin N) i) c P.val.val

theorem finiteD0Homogeneous_specialize (i : Fin 2) (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    finiteD0Homogeneous i N n (homogeneousSpecialize RationalFunction N n f) =
      homogeneousSpecialize RationalFunction N n
        (hallTransposeEnd RationalFunction n (scaledD0 i n) f) := by
  apply finiteHomogeneous_aeval_injective N n
  change MvPolynomial.aeval (independentNode RationalFunction)
    (finiteD0Value i N n (homogeneousSpecialize RationalFunction N n f)).val.val = _
  rw [finiteD0Value_aeval]
  exact finiteMacdonaldDifference_homogeneous i N n f

theorem finiteD0Homogeneous_difference (i : Fin 2) (N n : ℕ)
    (P : finiteHomogeneousSubmodule RationalFunction N n) :
    MvPolynomial.aeval (independentNode RationalFunction) (finiteD0Homogeneous i N n P).val.val =
      finiteMacdonaldDifference (Fin N) i P.val.val := by
  exact finiteD0Value_aeval i N n P

theorem finiteD0Homogeneous_parameterDualMacdonald (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) :
    finiteD0Homogeneous i N n
        (homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis i n μ)) =
      partitionCandidateEigenvalue μ •
        homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis i n μ) := by
  rw [finiteD0Homogeneous_specialize, hallTranspose_scaledD0_parameterDualMacdonald, map_smul]

theorem finite_parameterDualMacdonald_q_linearIndependent (N n : ℕ) :
    LinearIndependent RationalFunction (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} =>
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ.val)) := by
  with_unfolding_all
    let : AddCommGroup (finiteHomogeneousSubmodule RationalFunction N n) :=
      Module.addCommMonoidToAddCommGroup RationalFunction
    let : Module.IsTorsionFree RationalFunction (finiteHomogeneousSubmodule RationalFunction N n) :=
      DivisionSemiring.to_moduleIsTorsionFree
    let v : {μ : Nat.Partition n // partitionLength μ ≤ N} →
        finiteHomogeneousSubmodule RationalFunction N n := fun μ =>
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ.val)
    have he : ∀ μ : {μ : Nat.Partition n // partitionLength μ ≤ N},
        (finiteD0Homogeneous 0 N n).HasEigenvector (partitionCandidateEigenvalue μ.val) (v μ) := by
      intro μ
      refine ⟨?_, ?_⟩
      · exact Module.End.mem_eigenspace_iff.mpr (finiteD0Homogeneous_parameterDualMacdonald 0 N n μ.val)
      · intro hz
        apply finite_parameterDualMacdonald_q_ne_zero N n μ.val μ.property
        exact congrArg (fun P : finiteHomogeneousSubmodule RationalFunction N n => P.val.val) hz
    exact Module.End.eigenvectors_linearIndependent'
      (R := RationalFunction) (M := finiteHomogeneousSubmodule RationalFunction N n)
      (finiteD0Homogeneous 0 N n)
      (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} => partitionCandidateEigenvalue μ.val)
      ((partitionCandidateEigenvalue_injective n).comp Subtype.val_injective) v he

theorem partitionLength_ofSym_le_card (σ : Type*) [Fintype σ] [DecidableEq σ]
    {n : ℕ} (a : Sym σ n) : partitionLength (Nat.Partition.ofSym a) ≤ Fintype.card σ := by
  rw [partitionLength_eq_card]
  change (a.val.dedup.map a.val.count).card ≤ Fintype.card σ
  rw [Multiset.card_map]
  have h := Finset.card_le_univ a.val.toFinset
  exact h

theorem finite_msymm_zero_of_length (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : N < partitionLength μ) : MvPolynomial.msymm (Fin N) RationalFunction μ = 0 := by
  classical
  rw [msymm_eq_sum_monomial]
  apply Finset.sum_eq_zero
  intro a _
  have h := partitionLength_ofSym_le_card (Fin N) a.val
  rw [a.property, Fintype.card_fin] at h
  exact False.elim ((not_le_of_gt hμ) h)

theorem partitionRowPrefix_le_degree {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    partitionRowPrefix μ k ≤ n := by
  calc
    partitionRowPrefix μ k ≤ partitionRowPrefix μ (max k (partitionLength μ)) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    _ = n := partitionRowPrefix_stable μ (le_max_right _ _)

theorem partitionRowPrefix_lt_degree {n : ℕ} (μ : Nat.Partition n) (k : ℕ)
    (hk : k < partitionLength μ) : partitionRowPrefix μ k < n := by
  have hp := partitionRowPrefix_le_degree μ (k + 1)
  rw [partitionRowPrefix_succ] at hp
  have hr : 0 < partitionPaddedRow μ k := partitionRow_pos μ ⟨k, hk⟩
  omega

theorem partitionDominanceLE_length {n : ℕ} (μ ν : Nat.Partition n)
    (h : partitionDominanceLE μ ν) : partitionLength ν ≤ partitionLength μ := by
  by_contra hnot
  have hp := partitionRowPrefix_lt_degree ν (partitionLength μ) (lt_of_not_ge hnot)
  have hd := h (partitionLength μ)
  rw [partitionRowPrefix_at_length] at hd
  exact (not_lt_of_ge hd) hp

theorem finite_parameterDualMacdonald_q_eq_zero_of_length (N n : ℕ) (μ : Nat.Partition n)
    (hμ : N < partitionLength μ) :
    homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ) = 0 := by
  classical
  rw [← (monomialBasis RationalFunction n).sum_repr (parameterDualMacdonaldBasis 0 n μ)]
  simp only [map_sum, map_smul, homogeneousPolynomialSpecialize_monomialBasis]
  apply Finset.sum_eq_zero
  intro ν _
  by_cases hc : (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 0 n μ) ν = 0
  · rw [hc, zero_smul]
  · have hd := parameterDualMacdonald_q_support n μ ν hc
    have hl := partitionDominanceLE_length ν μ hd
    rw [finite_msymm_zero_of_length N ν (hμ.trans_le hl), smul_zero]

theorem finite_parameterDualMacdonald_q_span (N n : ℕ) :
    Submodule.span RationalFunction (Set.range (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} =>
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ.val))) = ⊤ := by
  classical
  apply top_unique
  intro P _
  obtain ⟨f, rfl⟩ := homogeneousSpecialize_surjective RationalFunction N n P
  rw [← (parameterDualMacdonaldBasis 0 n).sum_repr f, map_sum]
  apply Submodule.sum_mem
  intro μ _
  rw [map_smul]
  by_cases hμ : partitionLength μ ≤ N
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, hμ⟩, rfl⟩)
  · have hz : homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ) = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      exact finite_parameterDualMacdonald_q_eq_zero_of_length N n μ (lt_of_not_ge hμ)
    rw [hz, smul_zero]
    exact Submodule.zero_mem _

noncomputable def finiteParameterDualMacdonaldBasis (N n : ℕ) :
    Module.Basis {μ : Nat.Partition n // partitionLength μ ≤ N} RationalFunction
      (finiteHomogeneousSubmodule RationalFunction N n) :=
  Module.Basis.mk (finite_parameterDualMacdonald_q_linearIndependent N n)
    (finite_parameterDualMacdonald_q_span N n).ge

theorem finiteParameterDualMacdonaldBasis_apply (N n : ℕ)
    (μ : {μ : Nat.Partition n // partitionLength μ ≤ N}) :
    finiteParameterDualMacdonaldBasis N n μ =
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ.val) := by
  exact Module.Basis.mk_apply _ _ μ

theorem basis_eigenaction_coord {ι R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
    (b : Module.Basis ι R V) (A : Module.End R V) (c : ι → R)
    (hA : ∀ i, A (b i) = c i • b i) (v : V) (i : ι) :
    b.repr (A v) i = c i * b.repr v i := by
  classical
  have h : (b.coord i).comp A = c i • b.coord i := by
    apply b.ext
    intro j
    change b.repr (A (b j)) i = c i * b.repr (b j) i
    rw [hA, map_smul, Finsupp.smul_apply]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst j
      rfl
    · simp only [hj, ite_false, mul_zero]
  exact DFunLike.congr_fun h v

theorem basis_eigenvector_eq_leading_smul {ι R V : Type*} [CommRing R] [IsDomain R]
    [AddCommMonoid V] [Module R V] (b : Module.Basis ι R V) (A : Module.End R V) (c : ι → R)
    (hc : Function.Injective c) (hA : ∀ i, A (b i) = c i • b i)
    (μ : ι) (v : V) (hv : A v = c μ • v) : v = b.repr v μ • b μ := by
  classical
  apply b.repr.injective
  ext ν
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases hν : μ = ν
  · subst ν
    simp only [ite_true, mul_one]
  · rw [ite_eq_right hν, mul_zero]
    by_contra hn
    have he := congrArg (fun w : V => b.repr w ν) hv
    rw [basis_eigenaction_coord b A c hA, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
    exact hν (hc (mul_right_cancel₀ hn he)).symm

theorem finiteD0Homogeneous_eigenvector_eq_leading_smul (N n : ℕ)
    (μ : {μ : Nat.Partition n // partitionLength μ ≤ N})
    (P : finiteHomogeneousSubmodule RationalFunction N n)
    (hP : finiteD0Homogeneous 0 N n P = partitionCandidateEigenvalue μ.val • P) :
    P = (finiteParameterDualMacdonaldBasis N n).repr P μ • finiteParameterDualMacdonaldBasis N n μ := by
  apply basis_eigenvector_eq_leading_smul (finiteParameterDualMacdonaldBasis N n)
    (finiteD0Homogeneous 0 N n) (fun ν => partitionCandidateEigenvalue ν.val)
    ((partitionCandidateEigenvalue_injective n).comp Subtype.val_injective) _ μ P hP
  intro ν
  rw [finiteParameterDualMacdonaldBasis_apply, finiteD0Homogeneous_parameterDualMacdonald]

theorem aeval_fullColumn_update (σ : Type*) [Fintype σ] [DecidableEq σ]
    (j : σ) (a : IndependentVariableField σ) :
    MvPolynomial.aeval
        (Function.update (independentNode RationalFunction) j
          (a * independentNode RationalFunction j))
        (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ RationalFunction)) =
      a * MvPolynomial.aeval (independentNode RationalFunction)
        (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ RationalFunction)) := by
  simp only [map_prod, MvPolynomial.aeval_X]
  rw [Finset.prod_update_of_mem (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase, mul_assoc,
    Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]

theorem finiteMacdonaldDifference_fullColumn (σ : Type*) [Fintype σ] [DecidableEq σ]
    (i : Fin 2) (P : MvPolynomial σ RationalFunction) :
    finiteMacdonaldDifference σ i
        ((∏ j : σ, MvPolynomial.X j) * P) =
      algebraMap RationalFunction (IndependentVariableField σ) (parameter i) *
        MvPolynomial.aeval (independentNode RationalFunction)
          (∏ j : σ, (MvPolynomial.X j : MvPolynomial σ RationalFunction)) *
        finiteMacdonaldDifference σ i P +
      (1 - algebraMap RationalFunction (IndependentVariableField σ) (parameter i)) *
        algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev) ^ Fintype.card σ *
        MvPolynomial.aeval (independentNode RationalFunction)
          ((∏ j : σ, MvPolynomial.X j) * P) := by
  simp only [finiteMacdonaldDifference_apply, map_mul, aeval_fullColumn_update]
  let a := algebraMap RationalFunction (IndependentVariableField σ) (parameter i)
  let b := algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)
  let C := MvPolynomial.aeval (independentNode RationalFunction)
    (∏ j : σ, (MvPolynomial.X j : MvPolynomial σ RationalFunction))
  let V := MvPolynomial.aeval (independentNode RationalFunction) P
  let w := fun j : σ => (1 - b) *
    differenceWeight Finset.univ (independentNode RationalFunction) b j
  let S := fun j : σ => MvPolynomial.aeval
    (Function.update (independentNode RationalFunction) j
      (a * independentNode RationalFunction j)) P
  change b ^ Fintype.card σ * (C * V) + ∑ j, w j * (a * C * S j) =
    a * C * (b ^ Fintype.card σ * V + ∑ j, w j * S j) +
      (1 - a) * b ^ Fintype.card σ * (C * V)
  have hs : ∑ j, w j * (a * C * S j) = a * C * ∑ j, w j * S j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring


end LeanSF.CoefficientField
