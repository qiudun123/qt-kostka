module

public import SymmetricFunctions.D0MonicCoordinateFlags
public import SymmetricFunctions.ParameterSchurFlags
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The two actual parameter-scaled Schur dominance conditions characterize exactly the original D0 eigenline, including the zero vector. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

@[expose] def D0SchurConditions (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) : Prop :=
  (∀ ν, (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n f) ν ≠ 0 →
        partitionDominanceLE μ ν) ∧
  (∀ ν, (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n f) ν ≠ 0 →
        partitionDominanceLE μ.conjugate ν)

theorem D0SchurConditions_parameter (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) (hf : D0SchurConditions n μ f) :
    (∀ ν, (parameterCompleteBasis 0 n).repr f ν ≠ 0 → partitionDominanceLE μ ν) ∧
      (∀ ν, (parameterCompleteBasis 1 n).repr f ν ≠ 0 → partitionDominanceLE μ.conjugate ν) :=
  ⟨(parameterComplete_schur_support_iff 0 n μ f).mpr hf.1,
    (parameterComplete_schur_support_iff 1 n μ.conjugate f).mpr hf.2⟩

theorem D0SchurConditions_monic_support (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) (hf : D0SchurConditions n μ f)
    (ν : Nat.Partition n) (hν : (D0MonicEigenbasis n).repr f ν ≠ 0) : ν = μ := by
  have hp := D0SchurConditions_parameter n μ f hf
  have hq := (D0Monic_q_parameter_support_iff n μ f).mpr hp.1 ν hν
  have ht := D0Monic_t_conjugate_support n μ f hp.2 ν hν
  have hr : partitionDominanceLE ν μ := by
    simpa only [Nat.Partition.conjugate_conjugate] using partitionDominanceLE_conjugate ht
  exact (partitionDominanceLE_antisymm hq hr).symm

theorem D0SchurConditions_eq_smul (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) (hf : D0SchurConditions n μ f) :
    f = (D0MonicEigenbasis n).repr f μ • D0MonicEigenbasis n μ := by
  with_unfolding_all
    classical
    calc
      f = ∑ ν : Nat.Partition n, (D0MonicEigenbasis n).repr f ν • D0MonicEigenbasis n ν :=
        ((D0MonicEigenbasis n).sum_repr f).symm
      _ = _ := by
        refine Finset.sum_eq_single μ ?_ (by simp)
        intro ν _ hνμ
        have hc : (D0MonicEigenbasis n).repr f ν = 0 := by
          by_contra hn
          exact hνμ (D0SchurConditions_monic_support n μ f hf ν hn)
        rw [hc, zero_smul]

theorem D0SchurConditions_iff_eigenvalue (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    D0SchurConditions n μ f ↔ D0 f.val = partitionCandidateEigenvalue μ • f.val := by
  with_unfolding_all
    constructor
    · intro hf
      have hc := congrArg Subtype.val (D0SchurConditions_eq_smul n μ f hf)
      simp only [Submodule.coe_smul] at hc
      rw [hc, map_smul, D0MonicEigenbasis_eigenvalue, smul_smul, smul_smul, mul_comm]
    · intro hf
      constructor
      · apply (parameterComplete_schur_support_iff 0 n μ f).mp
        exact fun ν hν => D0_eigenvector_parameterComplete_support n μ f hf ν hν
      · apply (parameterComplete_schur_support_iff 1 n μ.conjugate f).mp
        exact fun ν hν => D0_eigenvector_tParameterComplete_support n μ f hf ν hν

theorem D0MonicEigenbasis_schurConditions (n : ℕ) (μ : Nat.Partition n) :
    D0SchurConditions n μ (D0MonicEigenbasis n μ) :=
  (D0SchurConditions_iff_eigenvalue n μ _).mpr (D0MonicEigenbasis_eigenvalue n μ)

theorem D0SchurConditions_unique_monic (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) (hf : D0SchurConditions n μ f)
    (hc : (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n f) μ = 1) :
    f = D0MonicEigenbasis n μ := by
  apply D0MonicEigenbasis_unique n μ f ((D0SchurConditions_iff_eigenvalue n μ f).mp hf)
  exact (parameterComplete_schur_leading_eq 0 n μ f (D0SchurConditions_parameter n μ f hf).1).trans hc

end LeanSF.CoefficientField
