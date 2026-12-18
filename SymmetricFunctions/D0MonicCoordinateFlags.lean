module

public import SymmetricFunctions.D0ConjugateCoordinates
public import SymmetricFunctions.PartitionConjugateDominance
public import SymmetricFunctions.PosetTriangularSupport
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual monic D0 coordinates recover both parameter dominance flags, with conjugation used as a proved reindexing of the second triangular basis. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem D0Monic_q_parameter_support_iff (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    (∀ ν, (D0MonicEigenbasis n).repr f ν ≠ 0 → partitionDominanceLE μ ν) ↔
      (∀ ν, (parameterCompleteBasis 0 n).repr f ν ≠ 0 → partitionDominanceLE μ ν) := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    exact basis_upper_support_iff (D0MonicEigenbasis n) (parameterCompleteBasis 0 n)
      (fun i j hij => D0MonicEigenbasis_support n j i hij)
      (fun i => by rw [D0MonicEigenbasis_leading]; exact isUnit_one)
      {ν | partitionDominanceLE μ ν}
      (fun i j hi hij => partitionDominanceLE_trans hi hij) f

noncomputable def D0ConjugateMonicEigenbasis (n : ℕ) : D0SpectralBasis n :=
  (D0MonicEigenbasis n).reindex (partitionConjugateEquiv n)

theorem D0ConjugateMonicEigenbasis_apply (n : ℕ) (μ : Nat.Partition n) :
    D0ConjugateMonicEigenbasis n μ = D0MonicEigenbasis n μ.conjugate := by
  with_unfolding_all
    rw [D0ConjugateMonicEigenbasis, Module.Basis.reindex_apply, partitionConjugateEquiv_symm_apply]

theorem D0ConjugateMonicEigenbasis_repr (n : ℕ) (f : homogeneousSubmodule RationalFunction n)
    (μ : Nat.Partition n) :
    (D0ConjugateMonicEigenbasis n).repr f μ = (D0MonicEigenbasis n).repr f μ.conjugate := by
  with_unfolding_all
    rw [D0ConjugateMonicEigenbasis, Module.Basis.repr_reindex_apply, partitionConjugateEquiv_symm_apply]

theorem D0ConjugateMonic_t_parameter_support_iff (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    (∀ ν, (D0ConjugateMonicEigenbasis n).repr f ν ≠ 0 → partitionDominanceLE μ ν) ↔
      (∀ ν, (parameterCompleteBasis 1 n).repr f ν ≠ 0 → partitionDominanceLE μ ν) := by
  with_unfolding_all
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    have hb : ∀ i j, (parameterCompleteBasis 1 n).repr (D0ConjugateMonicEigenbasis n j) i ≠ 0 → j ≤ i := by
      intro i j hij
      rw [D0ConjugateMonicEigenbasis_apply] at hij
      change partitionDominanceLE j i
      simpa only [Nat.Partition.conjugate_conjugate] using D0MonicEigenbasis_t_support n j.conjugate i hij
    have hd : ∀ i, IsUnit ((parameterCompleteBasis 1 n).repr (D0ConjugateMonicEigenbasis n i) i) := by
      intro i
      rw [D0ConjugateMonicEigenbasis_apply]
      apply isUnit_iff_ne_zero.mpr
      simpa only [Nat.Partition.conjugate_conjugate] using D0MonicEigenbasis_t_leading_ne_zero n i.conjugate
    exact basis_upper_support_iff (D0ConjugateMonicEigenbasis n) (parameterCompleteBasis 1 n)
      hb hd {ν | partitionDominanceLE μ ν}
      (fun i j hi hij => partitionDominanceLE_trans hi hij) f

theorem D0Monic_t_conjugate_support (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : ∀ ν, (parameterCompleteBasis 1 n).repr f ν ≠ 0 → partitionDominanceLE μ.conjugate ν) :
    ∀ ν, (D0MonicEigenbasis n).repr f ν ≠ 0 → partitionDominanceLE μ.conjugate ν.conjugate := by
  intro ν hν
  have hh := (D0ConjugateMonic_t_parameter_support_iff n μ.conjugate f).mpr hf
  apply hh ν.conjugate
  simpa only [D0ConjugateMonicEigenbasis_repr, Nat.Partition.conjugate_conjugate] using hν

end LeanSF.CoefficientField
