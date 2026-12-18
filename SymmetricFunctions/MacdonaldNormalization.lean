module

public import SymmetricFunctions.D0SchurIntersection
public import SymmetricFunctions.HallComplete
public import SymmetricFunctions.GlobalHall
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual classical normalization functional, uniqueness of the three defining conditions, and the exact remaining nonvanishing criterion for existence. No general nonvanishing or classical basis existence is asserted. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem hallForm_singleRow_eq_oneAlphabet (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    hallForm RationalFunction f.val (schur RationalFunction (Nat.Partition.indiscrete n)) =
      oneAlphabet RationalFunction f.val := by
  rw [schur_indiscrete, (hallForm_isSymm RationalFunction).eq]
  change hallForm RationalFunction (homogeneousComplete RationalFunction n).val f.val = _
  rw [hallForm_homogeneous, hallPairing_complete]

@[expose] noncomputable def macdonaldNormalization (n : ℕ) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction] RationalFunction :=
  (oneAlphabet RationalFunction).toLinearMap.comp (homogeneousSubmodule RationalFunction n).subtype

@[simp] theorem macdonaldNormalization_apply (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    macdonaldNormalization n f = oneAlphabet RationalFunction f.val := rfl

theorem macdonaldNormalization_eq_hall (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    macdonaldNormalization n f =
      hallForm RationalFunction f.val (schur RationalFunction (Nat.Partition.indiscrete n)) :=
  (hallForm_singleRow_eq_oneAlphabet n f).symm

@[expose] def modifiedMacdonaldConditions (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) : Prop :=
  D0SchurConditions n μ f ∧ macdonaldNormalization n f = 1

theorem modifiedMacdonaldConditions_iff_hall (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) :
    modifiedMacdonaldConditions n μ f ↔ D0SchurConditions n μ f ∧
      hallForm RationalFunction f.val (schur RationalFunction (Nat.Partition.indiscrete n)) = 1 := by
  rw [modifiedMacdonaldConditions, macdonaldNormalization_eq_hall]

theorem macdonaldNormalization_monic_ne_zero_of_conditions (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n) (hf : modifiedMacdonaldConditions n μ f) :
    macdonaldNormalization n (D0MonicEigenbasis n μ) ≠ 0 := by
  with_unfolding_all
    intro hzero
    have h := congrArg (macdonaldNormalization n) (D0SchurConditions_eq_smul n μ f hf.1)
    rw [map_smul, smul_eq_mul, hzero, mul_zero] at h
    exact one_ne_zero (hf.2.symm.trans h)

theorem modifiedMacdonaldConditions_unique (n : ℕ) (μ : Nat.Partition n)
    (f g : homogeneousSubmodule RationalFunction n)
    (hf : modifiedMacdonaldConditions n μ f) (hg : modifiedMacdonaldConditions n μ g) : f = g := by
  with_unfolding_all
    have hlinef := D0SchurConditions_eq_smul n μ f hf.1
    have hlineg := D0SchurConditions_eq_smul n μ g hg.1
    have hn := macdonaldNormalization_monic_ne_zero_of_conditions n μ f hf
    have hnf := congrArg (macdonaldNormalization n) hlinef
    have hng := congrArg (macdonaldNormalization n) hlineg
    simp only [map_smul, smul_eq_mul] at hnf hng
    have hc : (D0MonicEigenbasis n).repr f μ = (D0MonicEigenbasis n).repr g μ :=
      mul_right_cancel₀ hn (hnf.symm.trans (hf.2.trans hg.2.symm) |>.trans hng)
    calc
      f = (D0MonicEigenbasis n).repr f μ • D0MonicEigenbasis n μ := hlinef
      _ = (D0MonicEigenbasis n).repr g μ • D0MonicEigenbasis n μ := by rw [hc]
      _ = g := hlineg.symm

theorem modifiedMacdonaldConditions_existsUnique_iff (n : ℕ) (μ : Nat.Partition n) :
    (∃! f : homogeneousSubmodule RationalFunction n, modifiedMacdonaldConditions n μ f) ↔
      macdonaldNormalization n (D0MonicEigenbasis n μ) ≠ 0 := by
  with_unfolding_all
    constructor
    · rintro ⟨f, hf, _⟩
      exact macdonaldNormalization_monic_ne_zero_of_conditions n μ f hf
    · intro hn
      let f := (macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹ • D0MonicEigenbasis n μ
      have hf : modifiedMacdonaldConditions n μ f := by
        constructor
        · apply (D0SchurConditions_iff_eigenvalue n μ f).mpr
          change D0 ((macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹ •
            (D0MonicEigenbasis n μ).val) = _
          simp only [f, Submodule.coe_smul]
          rw [map_smul, D0MonicEigenbasis_eigenvalue, smul_smul, smul_smul, mul_comm]
        · change macdonaldNormalization n
            ((macdonaldNormalization n (D0MonicEigenbasis n μ))⁻¹ • D0MonicEigenbasis n μ) = 1
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
      exact ⟨f, hf, fun g hg => modifiedMacdonaldConditions_unique n μ g f hg hf⟩

end LeanSF.CoefficientField
