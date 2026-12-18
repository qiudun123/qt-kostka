module

public import SymmetricFunctions.ModifiedMacdonaldSpectral
public import SymmetricFunctions.DiagramSpectralRectangles
import Mathlib.Tactic.LinearCombination

/-! Actual D0 spectra in distinct homogeneous degrees are disjoint.
A shifted D0 is injective on every nonresonant homogeneous space; in particular
a smaller row eigenvalue uniquely determines the higher-degree recurrence. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem partitionCandidateEigenvalue_degree_eq {n m : ℕ}
    (μ : Nat.Partition n) (ν : Nat.Partition m)
    (h : partitionCandidateEigenvalue μ = partitionCandidateEigenvalue ν) : n=m := by
  have hd : YoungDiagram.ofPartition μ = YoungDiagram.ofPartition ν :=
    diagramCandidateEigenvalue_injective h
  have hc := congrArg YoungDiagram.card hd
  simpa only [YoungDiagram.card_ofPartition] using hc

theorem partitionCandidateEigenvalue_ne_of_degree_ne {n m : ℕ}
    (hnm : n ≠ m) (μ : Nat.Partition n) (ν : Nat.Partition m) :
    partitionCandidateEigenvalue μ ≠ partitionCandidateEigenvalue ν :=
  fun h => hnm (partitionCandidateEigenvalue_degree_eq μ ν h)

theorem shiftedD0Homogeneous_eq_diagonal (n : ℕ) (c : RationalFunction) :
    basisDiagonalOperator (modifiedMacdonaldBasis n)
      (fun μ => partitionCandidateEigenvalue μ-c) =
      D0SpectralEnd n-c • LinearMap.id := by
  apply (modifiedMacdonaldBasis n).ext
  intro μ
  rw [basisDiagonalOperator_basis]
  apply Subtype.ext
  simp only [Submodule.coe_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.coe_sub, D0SpectralEnd_coe]
  change (partitionCandidateEigenvalue μ-c) • modifiedMacdonald μ =
    D0 (modifiedMacdonald μ)-c • modifiedMacdonald μ
  rw [modifiedMacdonald_eigenvalue, sub_smul]

theorem D0_homogeneous_eigen_eq_zero {n : ℕ} (c : RationalFunction)
    (hc : ∀ μ : Nat.Partition n, partitionCandidateEigenvalue μ ≠ c)
    {f : Symmetric} (hf : IsHomogeneous f n) (hD : D0 f=c • f) : f=0 := by
  let b := modifiedMacdonaldBasis n
  let u (μ : Nat.Partition n) : RationalFunctionˣ :=
    Units.mk0 (partitionCandidateEigenvalue μ-c) (sub_ne_zero.mpr (hc μ))
  let e := basisDiagonalEquiv b u
  let F : homogeneousSubmodule RationalFunction n := ⟨f,hf⟩
  have hz : e F=0 := by
    change basisDiagonalOperator b (fun μ => (u μ : RationalFunction)) F=0
    change basisDiagonalOperator (modifiedMacdonaldBasis n)
      (fun μ => partitionCandidateEigenvalue μ-c) F=0
    rw [shiftedD0Homogeneous_eq_diagonal]
    apply Subtype.ext
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_sub, D0SpectralEnd_coe, Submodule.coe_smul, Submodule.coe_zero,
      F] using sub_eq_zero.mpr hD
  have hF : F=0 := e.injective (hz.trans (map_zero e).symm)
  exact congrArg Subtype.val hF

theorem shiftedD0_injOn_homogeneous (n : ℕ) (c : RationalFunction)
    (hc : ∀ μ : Nat.Partition n, partitionCandidateEigenvalue μ ≠ c) :
    Set.InjOn (fun f : Symmetric => D0 f-c • f) {f | IsHomogeneous f n} := by
  intro f hf g hg h
  apply sub_eq_zero.mp
  apply D0_homogeneous_eigen_eq_zero c hc (hf.sub hg)
  rw [map_sub, smul_sub]
  linear_combination h

theorem shiftedD0_injOn_of_degree_ne {n m : ℕ} (hnm : n ≠ m)
    (ν : Nat.Partition m) :
    Set.InjOn (fun f : Symmetric => D0 f-partitionCandidateEigenvalue ν • f)
      {f | IsHomogeneous f n} :=
  shiftedD0_injOn_homogeneous n (partitionCandidateEigenvalue ν)
    (fun μ => partitionCandidateEigenvalue_ne_of_degree_ne hnm μ ν)

theorem shiftedD0_row_injOn (m j : ℕ) (hm : 0 < m) :
    Set.InjOn (fun f : Symmetric => D0 f-(t+(1-t)*q^j) • f)
      {f | IsHomogeneous f (m+j)} := by
  with_unfolding_all
    have h := shiftedD0_injOn_of_degree_ne (n := m+j) (m := j)
      (by omega) (Nat.Partition.indiscrete j)
    rw [partitionCandidateEigenvalue_indiscrete] at h
    change Set.InjOn (fun f : Symmetric => D0 f-(t+(1-t)*q^j) • f)
      {f | IsHomogeneous f (m+j)} at h
    exact h

end LeanSF.CoefficientField

