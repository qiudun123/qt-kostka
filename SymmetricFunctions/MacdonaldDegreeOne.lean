module

public import SymmetricFunctions.DegreeOneFunctions
public import SymmetricFunctions.MacdonaldConstants
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual one-box classical Macdonald function and nabla action. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem modifiedMacdonald_one :
    modifiedMacdonald (Nat.Partition.indiscrete 1) = elementary RationalFunction 1 := by
  with_unfolding_all
    rw [modifiedMacdonald_indiscrete]
    simp only [geometricCompleteDenominator, Finset.range_one, Finset.prod_singleton,
      Nat.zero_add, pow_one]
    rw [parameterComplete, complete_one, ← powerSum_one RationalFunction,
      inverseOneMinusParameter_powerSum, smul_smul]
    simp only [PNat.val_ofNat, pow_one]
    change ((1 - q) * (1 - q)⁻¹) • powerSum RationalFunction 1 = powerSum RationalFunction 1
    have h : 1 - q ≠ 0 := by
      simpa only [pow_one, q] using one_sub_parameter_pow_ne_zero 0 1 Nat.zero_lt_one
    rw [mul_inv_cancel₀ h, one_smul]

theorem partitionT_one : partitionT (Nat.Partition.indiscrete 1) = 1 := by
  with_unfolding_all
    simp only [partitionT, partitionDiagram_indiscrete, diagramT, rectangleDiagram,
      Finset.range_one, Finset.singleton_product_singleton, Finset.prod_singleton,
      cellParameterWeight_origin]

theorem nabla_elementary_one : nabla (elementary RationalFunction 1) = elementary RationalFunction 1 := by
  simpa only [modifiedMacdonald_one, partitionT_one, one_smul] using
    nabla_modifiedMacdonald (Nat.Partition.indiscrete 1)

end LeanSF.CoefficientField
