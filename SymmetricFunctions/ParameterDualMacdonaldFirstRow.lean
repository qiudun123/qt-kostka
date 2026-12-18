module

public import SymmetricFunctions.ModifiedMacdonaldColumnShift
import all SymmetricFunctions.ModifiedMacdonaldColumnShift
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The second actual finite Macdonald spectrum and full-column shift, and
both highest one-variable coefficients proved by Hall duality and finite kernel annihilation. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel
open scoped Matrix

theorem finite_parameterDualMacdonald_t_ne_zero (N n : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) :
    homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ) ≠ 0 := by
  intro hz
  apply parameterDualMacdonald_t_leading_ne_zero n μ
  rw [← homogeneousPolynomialSpecialize_coeff_shape N n _ μ.conjugate hμ, hz]
  rfl

theorem finite_parameterDualMacdonald_t_eq_zero_of_length (N n : ℕ) (μ : Nat.Partition n)
    (hμ : N < partitionLength μ.conjugate) :
    homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ) = 0 := by
  classical
  rw [← (monomialBasis RationalFunction n).sum_repr (parameterDualMacdonaldBasis 1 n μ)]
  simp only [map_sum, map_smul, homogeneousPolynomialSpecialize_monomialBasis]
  apply Finset.sum_eq_zero
  intro ν _
  by_cases hc : (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 1 n μ) ν = 0
  · rw [hc, zero_smul]
  · have hd := parameterDualMacdonald_t_support n μ ν hc
    have hl := partitionDominanceLE_length ν μ.conjugate hd
    rw [finite_msymm_zero_of_length N ν (hμ.trans_le hl), smul_zero]

theorem finite_parameterDualMacdonald_t_linearIndependent (N n : ℕ) :
    LinearIndependent RationalFunction (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} =>
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ.val.conjugate)) := by
  with_unfolding_all
    let : AddCommGroup (finiteHomogeneousSubmodule RationalFunction N n) :=
      Module.addCommMonoidToAddCommGroup RationalFunction
    let : Module.IsTorsionFree RationalFunction (finiteHomogeneousSubmodule RationalFunction N n) :=
      DivisionSemiring.to_moduleIsTorsionFree
    let v : {μ : Nat.Partition n // partitionLength μ ≤ N} →
        finiteHomogeneousSubmodule RationalFunction N n := fun μ =>
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ.val.conjugate)
    have he : ∀ μ : {μ : Nat.Partition n // partitionLength μ ≤ N},
        (finiteD0Homogeneous 1 N n).HasEigenvector
          (partitionCandidateEigenvalue μ.val.conjugate) (v μ) := by
      intro μ
      refine ⟨?_, ?_⟩
      · exact Module.End.mem_eigenspace_iff.mpr
          (finiteD0Homogeneous_parameterDualMacdonald 1 N n μ.val.conjugate)
      · intro hz
        apply finite_parameterDualMacdonald_t_ne_zero N n μ.val.conjugate
          (by simpa only [Nat.Partition.conjugate_conjugate] using μ.property)
        exact congrArg (fun P : finiteHomogeneousSubmodule RationalFunction N n => P.val.val) hz
    have hc : Function.Injective (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} =>
        partitionCandidateEigenvalue μ.val.conjugate) :=
      (partitionCandidateEigenvalue_injective n).comp
        ((partitionConjugateEquiv n).injective.comp Subtype.val_injective)
    exact Module.End.eigenvectors_linearIndependent'
      (R := RationalFunction) (M := finiteHomogeneousSubmodule RationalFunction N n)
      (finiteD0Homogeneous 1 N n)
      (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} => partitionCandidateEigenvalue μ.val.conjugate)
      hc v he

theorem finite_parameterDualMacdonald_t_span (N n : ℕ) :
    Submodule.span RationalFunction (Set.range (fun μ : {μ : Nat.Partition n // partitionLength μ ≤ N} =>
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ.val.conjugate))) = ⊤ := by
  classical
  apply top_unique
  intro P _
  obtain ⟨f, rfl⟩ := homogeneousSpecialize_surjective RationalFunction N n P
  rw [← (parameterDualMacdonaldBasis 1 n).sum_repr f, map_sum]
  apply Submodule.sum_mem
  intro μ _
  rw [map_smul]
  by_cases hμ : partitionLength μ.conjugate ≤ N
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨μ.conjugate, hμ⟩, by simp only [Nat.Partition.conjugate_conjugate]⟩
  · have hz : homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ) = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      exact finite_parameterDualMacdonald_t_eq_zero_of_length N n μ (lt_of_not_ge hμ)
    rw [hz, smul_zero]
    exact Submodule.zero_mem _

noncomputable def finiteConjugateParameterDualMacdonaldBasis (N n : ℕ) :
    Module.Basis {μ : Nat.Partition n // partitionLength μ ≤ N} RationalFunction
      (finiteHomogeneousSubmodule RationalFunction N n) :=
  Module.Basis.mk (finite_parameterDualMacdonald_t_linearIndependent N n)
    (finite_parameterDualMacdonald_t_span N n).ge

theorem finiteConjugateParameterDualMacdonaldBasis_apply (N n : ℕ)
    (μ : {μ : Nat.Partition n // partitionLength μ ≤ N}) :
    finiteConjugateParameterDualMacdonaldBasis N n μ =
      homogeneousSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ.val.conjugate) := by
  exact Module.Basis.mk_apply _ _ μ

theorem finiteD0Homogeneous_conjugate_eigenvector_eq_leading_smul (N n : ℕ)
    (μ : {μ : Nat.Partition n // partitionLength μ ≤ N})
    (P : finiteHomogeneousSubmodule RationalFunction N n)
    (hP : finiteD0Homogeneous 1 N n P = partitionCandidateEigenvalue μ.val.conjugate • P) :
    P = (finiteConjugateParameterDualMacdonaldBasis N n).repr P μ •
      finiteConjugateParameterDualMacdonaldBasis N n μ := by
  apply basis_eigenvector_eq_leading_smul (finiteConjugateParameterDualMacdonaldBasis N n)
    (finiteD0Homogeneous 1 N n) (fun ν => partitionCandidateEigenvalue ν.val.conjugate)
    ((partitionCandidateEigenvalue_injective n).comp
      ((partitionConjugateEquiv n).injective.comp Subtype.val_injective)) _ μ P hP
  intro ν
  rw [finiteConjugateParameterDualMacdonaldBasis_apply, finiteD0Homogeneous_parameterDualMacdonald]

theorem partitionColumnShift_conjugate_eigenvalue (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    partitionCandidateEigenvalue (partitionColumnShift N μ hμ).conjugate =
      t * partitionCandidateEigenvalue μ.conjugate + (1 - t) * q ^ N := by
  rw [partitionCandidateEigenvalue_conjugate_rows (partitionColumnShift N μ hμ) N
    (by rw [partitionColumnShift_length]), partitionCandidateEigenvalue_conjugate_rows μ N hμ]
  have hs : (∑ i ∈ Finset.range N, q ^ i * t ^ partitionPaddedRow (partitionColumnShift N μ hμ) i) =
      t * ∑ i ∈ Finset.range N, q ^ i * t ^ partitionPaddedRow μ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show partitionPaddedRow (partitionColumnShift N μ hμ) i = partitionPaddedRow μ i + 1 from
      partitionColumnShift_row N μ hμ ⟨i, Finset.mem_range.mp hi⟩, pow_succ]
    ring
  rw [hs]
  ring

theorem homogeneousColumnMultiply_conjugate_finite_eigenvalue (N n : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    finiteD0Homogeneous 1 N (n + N)
        (homogeneousSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate))) =
      partitionCandidateEigenvalue (partitionColumnShift N μ hμ).conjugate •
        homogeneousSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate)) := by
  apply finiteHomogeneous_aeval_injective N (n + N)
  dsimp only
  rw [finiteD0Homogeneous_difference]
  change finiteMacdonaldDifference (Fin N) 1
      (homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate))) =
    MvPolynomial.aeval (independentNode RationalFunction)
      (partitionCandidateEigenvalue (partitionColumnShift N μ hμ).conjugate •
        homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate)))
  rw [homogeneousColumnMultiply_polynomial, map_smul, Algebra.smul_def,
    finiteMacdonaldDifference_fullColumn, finiteMacdonaldDifference_parameterDualMacdonald,
    partitionColumnShift_conjugate_eigenvalue]
  simp only [map_add, map_mul, map_sub, map_one, map_pow, Fintype.card_fin]
  change _ =
    (algebraMap RationalFunction (IndependentVariableField (Fin N)) t *
        algebraMap RationalFunction (IndependentVariableField (Fin N)) (partitionCandidateEigenvalue μ.conjugate) +
      (1 - algebraMap RationalFunction (IndependentVariableField (Fin N)) t) *
        algebraMap RationalFunction (IndependentVariableField (Fin N)) q ^ N) * _
  have ht : parameter (1 : Fin 2) = t := rfl
  have hq : parameter (1 : Fin 2).rev = q := rfl
  rw [ht, hq]
  ring

theorem finite_parameterDualMacdonald_conjugate_fullColumn (N n : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧
      (∏ j : Fin N, MvPolynomial.X j) *
          homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 1 n μ.conjugate) =
        c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (parameterDualMacdonaldBasis 1 (n + N) (partitionColumnShift N μ hμ).conjugate) := by
  classical
  let P := homogeneousSpecialize RationalFunction N (n + N)
    (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate))
  let shifted : {ν : Nat.Partition (n + N) // partitionLength ν ≤ N} :=
    ⟨partitionColumnShift N μ hμ, by rw [partitionColumnShift_length]⟩
  let c := (finiteConjugateParameterDualMacdonaldBasis N (n + N)).repr P shifted
  have hu := finiteD0Homogeneous_conjugate_eigenvector_eq_leading_smul N (n + N) shifted P
    (homogeneousColumnMultiply_conjugate_finite_eigenvalue N n μ hμ)
  change P = c • finiteConjugateParameterDualMacdonaldBasis N (n + N) shifted at hu
  have hC : (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) RationalFunction)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => MvPolynomial.X_ne_zero j)
  have hP : P ≠ 0 := by
    intro hz
    have hp := congrArg (fun Q : finiteHomogeneousSubmodule RationalFunction N (n + N) => Q.val.val) hz
    change homogeneousPolynomialSpecialize RationalFunction N (n + N)
      (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate)) = 0 at hp
    rw [homogeneousColumnMultiply_polynomial] at hp
    exact (mul_ne_zero hC (finite_parameterDualMacdonald_t_ne_zero N n μ.conjugate
      (by simpa only [Nat.Partition.conjugate_conjugate] using hμ))) hp
  refine ⟨c, ?_, ?_⟩
  · intro hc
    rw [hc, zero_smul] at hu
    exact hP hu
  · rw [finiteConjugateParameterDualMacdonaldBasis_apply] at hu
    have hp := congrArg (fun Q : finiteHomogeneousSubmodule RationalFunction N (n + N) => Q.val.val) hu
    change homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 1 n μ.conjugate)) =
      c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (parameterDualMacdonaldBasis 1 (n + N) (partitionColumnShift N μ hμ).conjugate) at hp
    rw [homogeneousColumnMultiply_polynomial] at hp
    exact hp

theorem partitionColumnShift_injective (N : ℕ) {n : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (h : partitionColumnShift N μ hμ = partitionColumnShift N ν hν) : μ = ν := by
  apply partitionPaddedRow_injective μ ν hμ hν
  intro j
  have hr := congrArg (fun ξ : Nat.Partition (n + N) => partitionPaddedRow ξ j) h
  rw [partitionColumnShift_row, partitionColumnShift_row] at hr
  exact Nat.add_right_cancel hr

noncomputable def orientedParameterDualMacdonaldBasis (i : Fin 2) (n : ℕ) :
    Module.Basis (Nat.Partition n) RationalFunction (homogeneousSubmodule RationalFunction n) :=
  if i = 0 then parameterDualMacdonaldBasis 0 n
  else (parameterDualMacdonaldBasis 1 n).reindex (partitionConjugateEquiv n)

theorem orientedParameterDualMacdonaldBasis_zero (n : ℕ) :
    orientedParameterDualMacdonaldBasis 0 n = parameterDualMacdonaldBasis 0 n := by
  simp only [orientedParameterDualMacdonaldBasis, ite_true]

theorem orientedParameterDualMacdonaldBasis_one_apply (n : ℕ) (μ : Nat.Partition n) :
    orientedParameterDualMacdonaldBasis 1 n μ = parameterDualMacdonaldBasis 1 n μ.conjugate := by
  simp only [orientedParameterDualMacdonaldBasis, show (1 : Fin 2) ≠ 0 from by decide,
    ite_false, Module.Basis.reindex_apply, partitionConjugateEquiv_symm_apply]

noncomputable def orientedMacdonaldStarNorm (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) : RationalFunction :=
  if i = 0 then modifiedMacdonaldStarNorm n μ else modifiedMacdonaldStarNorm n μ.conjugate

theorem orientedMacdonaldStarNorm_ne_zero (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    orientedMacdonaldStarNorm i n μ ≠ 0 := by
  unfold orientedMacdonaldStarNorm
  split_ifs
  · exact modifiedMacdonaldStarNorm_ne_zero n μ
  · exact modifiedMacdonaldStarNorm_ne_zero n μ.conjugate

theorem omega_parameterDualMacdonaldBasis_coe (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    omega RationalFunction (parameterDualMacdonaldBasis i n μ).val =
      oneMinusParameter i.rev (modifiedMacdonald μ) := by
  rw [parameterDualMacdonaldBasis_coe, parameterCompleteCoordinates_apply, omega_apply_apply]

theorem homogeneousOmega_parameterDualMacdonaldBasis (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    homogeneousOmega RationalFunction n (parameterDualMacdonaldBasis i n μ) =
      homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i.rev) n
        (modifiedMacdonaldBasis n μ) := by
  apply Subtype.ext
  exact omega_parameterDualMacdonaldBasis_coe i n μ

theorem hallForm_orientedParameterDualMacdonald (i : Fin 2) (n : ℕ) (μ ν : Nat.Partition n) :
    hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n μ.conjugate).val)
        (orientedParameterDualMacdonaldBasis i n ν).val =
      if μ = ν then orientedMacdonaldStarNorm i n μ else 0 := by
  with_unfolding_all
    classical
    fin_cases i
    · change hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis 1 n μ.conjugate).val)
        (orientedParameterDualMacdonaldBasis 0 n ν).val = _
      rw [orientedParameterDualMacdonaldBasis_zero, orientedParameterDualMacdonaldBasis_one_apply,
        Nat.Partition.conjugate_conjugate, omega_parameterDualMacdonaldBasis_coe]
      exact hallForm_scaled_modifiedMacdonald_parameterDual 0 n μ ν
    · change hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis 0 n μ.conjugate).val)
        (orientedParameterDualMacdonaldBasis 1 n ν).val = _
      rw [orientedParameterDualMacdonaldBasis_zero, orientedParameterDualMacdonaldBasis_one_apply,
        omega_parameterDualMacdonaldBasis_coe]
      have hc : μ.conjugate = ν.conjugate ↔ μ = ν := by
        constructor
        · intro h
          simpa only [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h
        · exact congrArg Nat.Partition.conjugate
      change hallForm RationalFunction (oneMinusParameter 1 (modifiedMacdonald μ.conjugate))
          (parameterDualMacdonaldBasis 1 n ν.conjugate).val =
        if μ = ν then modifiedMacdonaldStarNorm n μ.conjugate else 0
      simpa only [hc]
        using hallForm_scaled_modifiedMacdonald_parameterDual 1 n μ.conjugate ν.conjugate

theorem hallForm_orientedParameterDualMacdonald_repr (i : Fin 2) (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n) :
    hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n μ.conjugate).val) f.val =
      orientedMacdonaldStarNorm i n μ * (orientedParameterDualMacdonaldBasis i n).repr f μ := by
  classical
  have h := congrArg (fun g : homogeneousSubmodule RationalFunction n =>
    hallForm RationalFunction
      (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n μ.conjugate).val) g.val)
    ((orientedParameterDualMacdonaldBasis i n).sum_repr f)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul,
    hallForm_orientedParameterDualMacdonald, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm] using h.symm

theorem orientedParameterDualMacdonald_omega_complete_support (i : Fin 2) (n : ℕ)
    (μ ν : Nat.Partition n)
    (hν : (completeBasis RationalFunction n).repr
      (homogeneousOmega RationalFunction n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionDominanceLE μ.conjugate ν := by
  with_unfolding_all
    fin_cases i
    · change (completeBasis RationalFunction n).repr
        (homogeneousOmega RationalFunction n (orientedParameterDualMacdonaldBasis 0 n μ)) ν ≠ 0 at hν
      rw [orientedParameterDualMacdonaldBasis_zero, homogeneousOmega_parameterDualMacdonaldBasis] at hν
      apply D0_eigenvector_tParameterComplete_support n μ (modifiedMacdonaldBasis n μ)
        (modifiedMacdonald_eigenvalue μ) ν
      exact hν
    · change (completeBasis RationalFunction n).repr
        (homogeneousOmega RationalFunction n (orientedParameterDualMacdonaldBasis 1 n μ)) ν ≠ 0 at hν
      rw [orientedParameterDualMacdonaldBasis_one_apply, homogeneousOmega_parameterDualMacdonaldBasis] at hν
      apply D0_eigenvector_parameterComplete_support n μ.conjugate (modifiedMacdonaldBasis n μ.conjugate)
        (modifiedMacdonald_eigenvalue μ.conjugate) ν
      exact hν

theorem hallForm_specialize_kernel_complete_support (N n : ℕ)
    (f g : homogeneousSubmodule RationalFunction n)
    (hf : homogeneousPolynomialSpecialize RationalFunction N n f = 0)
    (hg : ∀ ν, (completeBasis RationalFunction n).repr g ν ≠ 0 → partitionLength ν ≤ N) :
    hallForm RationalFunction f.val g.val = 0 := by
  classical
  rw [hallForm_homogeneous, ← (completeBasis RationalFunction n).sum_repr g]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro ν _
  by_cases hc : (completeBasis RationalFunction n).repr g ν = 0
  · rw [hc, zero_mul]
  · rw [(hallPairing_isSymm n).eq, hallPairing_completeBasis_eq_monomialCoeff,
      ← homogeneousPolynomialSpecialize_coeff_shape N n f ν (hg ν hc), hf]
    change _ * (0 : RationalFunction) = 0
    exact mul_zero _

theorem hallForm_orientedParameterDualMacdonald_specialize_kernel (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ.conjugate ≤ N)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : homogeneousPolynomialSpecialize RationalFunction N n f = 0) :
    hallForm RationalFunction f.val
      (omega RationalFunction (orientedParameterDualMacdonaldBasis i n μ).val) = 0 := by
  apply hallForm_specialize_kernel_complete_support N n f
    (homogeneousOmega RationalFunction n (orientedParameterDualMacdonaldBasis i n μ)) hf
  intro ν hν
  exact (partitionDominanceLE_length μ.conjugate ν
    (orientedParameterDualMacdonald_omega_complete_support i n μ ν hν)).trans hμ

theorem finite_orientedParameterDualMacdonald_fullColumn (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧
      (∏ j : Fin N, MvPolynomial.X j) *
          homogeneousPolynomialSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis i n μ) =
        c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (orientedParameterDualMacdonaldBasis i (n + N) (partitionColumnShift N μ hμ)) := by
  with_unfolding_all
    fin_cases i
    · simpa [orientedParameterDualMacdonaldBasis]
        using finite_parameterDualMacdonald_fullColumn N n μ hμ
    · simpa [orientedParameterDualMacdonaldBasis, Module.Basis.reindex_apply]
        using finite_parameterDualMacdonald_conjugate_fullColumn N n μ hμ

theorem finite_orientedParameterDualMacdonald_eq_zero_of_length (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : N < partitionLength μ) :
    homogeneousPolynomialSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis i n μ) = 0 := by
  with_unfolding_all
    fin_cases i
    · change homogeneousPolynomialSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis 0 n μ) = 0
      rw [orientedParameterDualMacdonaldBasis_zero]
      exact finite_parameterDualMacdonald_q_eq_zero_of_length N n μ hμ
    · change homogeneousPolynomialSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis 1 n μ) = 0
      rw [orientedParameterDualMacdonaldBasis_one_apply]
      exact finite_parameterDualMacdonald_t_eq_zero_of_length N n μ.conjugate
        (by simpa only [Nat.Partition.conjugate_conjugate] using hμ)

noncomputable def partitionFirstRowInsert (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) : Nat.Partition (n + N) :=
  (partitionColumnShift N μ.conjugate hμ).conjugate

theorem partitionFirstRowInsert_conjugate (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) :
    (partitionFirstRowInsert N μ hμ).conjugate = partitionColumnShift N μ.conjugate hμ := by
  exact Nat.Partition.conjugate_conjugate _

theorem partitionFirstRowInsert_conjugate_length (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ N) :
    partitionLength (partitionFirstRowInsert N μ hμ).conjugate = N := by
  rw [partitionFirstRowInsert_conjugate, partitionColumnShift_length]

theorem orientedParameterDualMacdonald_firstRow_pairing (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ.conjugate ≤ N)
    (ν : Nat.Partition n) :
    let inserted := partitionFirstRowInsert N μ hμ
    let g := perp RationalFunction (complete RationalFunction N)
      (orientedParameterDualMacdonaldBasis i (n + N) inserted).val
    if partitionLength ν.conjugate ≤ N then
      ∃ c : RationalFunction, c ≠ 0 ∧
        hallForm RationalFunction
            (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val) g =
          c * (if μ = ν then orientedMacdonaldStarNorm i.rev (n + N) inserted.conjugate else 0)
    else hallForm RationalFunction
      (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val) g = 0 := by
  classical
  let inserted := partitionFirstRowInsert N μ hμ
  let fν := homogeneousColumnMultiply N n (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate)
  have hInserted : partitionLength inserted.conjugate ≤ N := by
    exact (partitionFirstRowInsert_conjugate_length N μ hμ).le
  have hp : hallForm RationalFunction
      (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val)
      (perp RationalFunction (complete RationalFunction N)
        (orientedParameterDualMacdonaldBasis i (n + N) inserted).val) =
      hallForm RationalFunction fν.val
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i (n + N) inserted).val) := by
    rw [← perp_adjoint, ← hallForm_omega_adjoint]
    apply congrArg (fun f : Symmetric => hallForm RationalFunction f
      (orientedParameterDualMacdonaldBasis i (n + N) inserted).val)
    change complete RationalFunction N *
      omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val =
      omega RationalFunction
        ((orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val * elementary RationalFunction N)
    rw [map_mul, omega_elementary]
    exact mul_comm _ _
  dsimp only
  by_cases hν : partitionLength ν.conjugate ≤ N
  · rw [ite_eq_left hν]
    obtain ⟨c, hc, he⟩ := finite_orientedParameterDualMacdonald_fullColumn i.rev N n ν.conjugate hν
    let shifted := partitionColumnShift N ν.conjugate hν
    have hk : homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (fν - c • orientedParameterDualMacdonaldBasis i.rev (n + N) shifted) = 0 := by
      change (specialize RationalFunction N
        (fν.val - c • (orientedParameterDualMacdonaldBasis i.rev (n + N) shifted).val)).val = 0
      rw [map_sub, map_smul]
      change homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate)) - _ = 0
      rw [homogeneousColumnMultiply_polynomial, he]
      change c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (orientedParameterDualMacdonaldBasis i.rev (n + N) shifted) -
          c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
            (orientedParameterDualMacdonaldBasis i.rev (n + N) shifted) = 0
      exact sub_self _
    have hz := hallForm_orientedParameterDualMacdonald_specialize_kernel i N (n + N) inserted hInserted
      (fν - c • orientedParameterDualMacdonaldBasis i.rev (n + N) shifted) hk
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hz
    have hpair : hallForm RationalFunction
        (orientedParameterDualMacdonaldBasis i.rev (n + N) shifted).val
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i (n + N) inserted).val) =
        if μ = ν then orientedMacdonaldStarNorm i.rev (n + N) inserted.conjugate else 0 := by
      rw [(hallForm_isSymm RationalFunction).eq]
      have hi := hallForm_orientedParameterDualMacdonald i.rev (n + N) inserted.conjugate shifted
      simp only [Fin.rev_rev, Nat.Partition.conjugate_conjugate] at hi
      rw [hi]
      have heq : inserted.conjugate = shifted ↔ μ = ν := by
        constructor
        · intro h
          change (partitionFirstRowInsert N μ hμ).conjugate = partitionColumnShift N ν.conjugate hν at h
          rw [partitionFirstRowInsert_conjugate] at h
          have hh := partitionColumnShift_injective N μ.conjugate ν.conjugate hμ hν h
          simpa only [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate hh
        · intro h
          subst ν
          exact partitionFirstRowInsert_conjugate N μ hμ
      simp only [heq]
    refine ⟨c, hc, ?_⟩
    rw [hp, ← hpair]
    exact sub_eq_zero.mp hz
  · rw [ite_eq_right hν]
    have hk : homogeneousPolynomialSpecialize RationalFunction N (n + N) fν = 0 := by
      rw [homogeneousColumnMultiply_polynomial,
        finite_orientedParameterDualMacdonald_eq_zero_of_length i.rev N n ν.conjugate
          (lt_of_not_ge hν), mul_zero]
    rw [hp]
    exact hallForm_orientedParameterDualMacdonald_specialize_kernel i N (n + N) inserted hInserted fν hk

theorem orientedParameterDualMacdonald_firstRow (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ.conjugate ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧
      (addOneAlphabet RationalFunction
          (orientedParameterDualMacdonaldBasis i (n + N) (partitionFirstRowInsert N μ hμ)).val).coeff N =
        c • (orientedParameterDualMacdonaldBasis i n μ).val := by
  classical
  let inserted := partitionFirstRowInsert N μ hμ
  let g : homogeneousSubmodule RationalFunction n :=
    ⟨perp RationalFunction (complete RationalFunction N)
        (orientedParameterDualMacdonaldBasis i (n + N) inserted).val,
      by
        change IsHomogeneous (perp RationalFunction (complete RationalFunction N)
          (orientedParameterDualMacdonaldBasis i (n + N) inserted).val) n
        simpa only [Nat.add_sub_cancel] using (perp_isHomogeneous RationalFunction
        (complete_isHomogeneous RationalFunction N)
        (orientedParameterDualMacdonaldBasis i (n + N) inserted).property)⟩
  let c := (orientedParameterDualMacdonaldBasis i n).repr g μ
  have hcoord : ∀ ν : Nat.Partition n, ν ≠ μ →
      (orientedParameterDualMacdonaldBasis i n).repr g ν = 0 := by
    intro ν hνμ
    have hp := orientedParameterDualMacdonald_firstRow_pairing i N n μ hμ ν
    dsimp only at hp
    have hz : hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val) g.val = 0 := by
      by_cases hν : partitionLength ν.conjugate ≤ N
      · rw [ite_eq_left hν] at hp
        obtain ⟨d, _, hd⟩ := hp
        simpa only [show μ ≠ ν from Ne.symm hνμ, ite_false, mul_zero] using hd
      · rw [ite_eq_right hν] at hp
        exact hp
    rw [hallForm_orientedParameterDualMacdonald_repr] at hz
    exact (mul_eq_zero.mp hz).resolve_left (orientedMacdonaldStarNorm_ne_zero i n ν)
  have hg : g = c • orientedParameterDualMacdonaldBasis i n μ := by
    apply (orientedParameterDualMacdonaldBasis i n).repr.injective
    ext ν
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases h : μ = ν
    · subst ν
      simp only [ite_true, mul_one]
      rfl
    · rw [ite_eq_right h, mul_zero]
      exact hcoord ν (Ne.symm h)
  have hc : c ≠ 0 := by
    have hp := orientedParameterDualMacdonald_firstRow_pairing i N n μ hμ μ
    dsimp only at hp
    rw [ite_eq_left hμ] at hp
    obtain ⟨d, hd, hp⟩ := hp
    simp only [ite_true] at hp
    have hn : hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n μ.conjugate).val) g.val ≠ 0 := by
      rw [hp]
      exact mul_ne_zero hd (orientedMacdonaldStarNorm_ne_zero i.rev (n + N) inserted.conjugate)
    intro hz
    apply hn
    rw [hallForm_orientedParameterDualMacdonald_repr]
    change orientedMacdonaldStarNorm i n μ * c = 0
    rw [hz, mul_zero]
  refine ⟨c, hc, ?_⟩
  rw [← perp_complete_eq_addOneCoefficient]
  exact congrArg Subtype.val hg

end LeanSF.CoefficientField
