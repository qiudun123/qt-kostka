module

public import SymmetricFunctions.ZeroAlphabet
public import SymmetricFunctions.MacdonaldPiNabla
public import SymmetricFunctions.ModifiedMacdonaldRows
public import SymmetricFunctions.GradedPlethysticAlphabet
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Genuine empty-partition and augmentation behavior of Pi, nabla and X/M substitution. -/

public section

namespace LeanSF

theorem partitionDiagram_zero_cells (μ : Nat.Partition 0) : (YoungDiagram.ofPartition μ).cells = ∅ := by
  apply Finset.card_eq_zero.mp
  exact YoungDiagram.card_ofPartition μ

namespace CoefficientField

open SymmetricFunction

@[simp] theorem partitionT_zero (μ : Nat.Partition 0) : partitionT μ = 1 := by
  simp only [partitionT, diagramT, partitionDiagram_zero_cells, Finset.prod_empty]

@[simp] theorem partitionPi_zero (μ : Nat.Partition 0) : partitionPi μ = 1 := by
  simp only [partitionPi, diagramPi, partitionDiagram_zero_cells, Finset.erase_empty, Finset.prod_empty]

@[simp] theorem nabla_one : nabla (1 : Symmetric) = 1 := by
  simpa only [modifiedMacdonald_zero, partitionT_zero, one_smul] using
    nabla_modifiedMacdonald (Nat.Partition.indiscrete 0)

@[simp] theorem macdonaldPi_one : macdonaldPi (1 : Symmetric) = 1 := by
  simpa only [modifiedMacdonald_zero, partitionPi_zero, one_smul] using
    macdonaldPi_modifiedMacdonald (Nat.Partition.indiscrete 0)

@[simp] theorem nabla_symm_one : nabla.symm (1 : Symmetric) = 1 := by
  apply nabla.injective
  rw [LinearEquiv.apply_symm_apply, nabla_one]

@[simp] theorem macdonaldPi_symm_one : macdonaldPi.symm (1 : Symmetric) = 1 := by
  apply macdonaldPi.injective
  rw [LinearEquiv.apply_symm_apply, macdonaldPi_one]

@[simp] theorem macdonaldPi_C (r : RationalFunction) : macdonaldPi (MvPolynomial.C r) = MvPolynomial.C r := by
  with_unfolding_all
    have hC : (MvPolynomial.C r : Symmetric) = r • (1 : Symmetric) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hC, map_smul, macdonaldPi_one]

@[simp] theorem zeroAlphabet_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) :
    zeroAlphabet RationalFunction (modifiedMacdonald μ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [modifiedMacdonald_zero, map_one, ite_eq_left rfl]
  · rw [ite_eq_right hn]
    exact zeroAlphabet_of_isHomogeneous_pos RationalFunction (modifiedMacdonald_isHomogeneous μ)
      (Nat.pos_of_ne_zero hn)

@[simp] theorem zeroAlphabet_divideM (f : Symmetric) :
    zeroAlphabet RationalFunction (divideM f) = zeroAlphabet RationalFunction f := by
  with_unfolding_all
    have h : (zeroAlphabet RationalFunction).comp divideM.toAlgHom = zeroAlphabet RationalFunction := by
      apply power_algHom_ext
      intro j
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, divideM_powerSum, map_smul,
        zeroAlphabet_of_isHomogeneous_pos RationalFunction (powerSum_isHomogeneous RationalFunction j) j.property,
        smul_zero]
    exact DFunLike.congr_fun h f

theorem zeroAlphabet_macdonaldPi (f : Symmetric) :
    zeroAlphabet RationalFunction (macdonaldPi f) = zeroAlphabet RationalFunction f := by
  with_unfolding_all
    have h : (zeroAlphabet RationalFunction).toLinearMap.comp macdonaldPi.toLinearMap =
        (zeroAlphabet RationalFunction).toLinearMap := by
      apply modifiedMacdonaldGlobalBasis.ext
      rintro ⟨n, μ⟩
      change zeroAlphabet RationalFunction (macdonaldPi (modifiedMacdonaldGlobalBasis ⟨n, μ⟩)) =
        zeroAlphabet RationalFunction (modifiedMacdonaldGlobalBasis ⟨n, μ⟩)
      rw [modifiedMacdonaldGlobalBasis_apply, macdonaldPi_modifiedMacdonald, map_smul,
        zeroAlphabet_modifiedMacdonald, smul_eq_mul]
      by_cases hn : n = 0
      · subst n
        rw [ite_eq_left rfl, partitionPi_zero, one_mul]
      · rw [ite_eq_right hn, mul_zero]
    exact DFunLike.congr_fun h f

theorem zeroAlphabet_macdonaldPi_symm (f : Symmetric) :
    zeroAlphabet RationalFunction (macdonaldPi.symm f) = zeroAlphabet RationalFunction f := by
  simpa only [LinearEquiv.apply_symm_apply] using (zeroAlphabet_macdonaldPi (macdonaldPi.symm f)).symm

end CoefficientField
end LeanSF
