module

public import SymmetricFunctions.ModifiedMacdonaldBasis
public import SymmetricFunctions.ParameterCompleteNormalization
public import SymmetricFunctions.DiagramSpectralRectangles
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual original q/t single-row and single-column classical modified Macdonald formulas, including the empty partition. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem modifiedMacdonald_eq_normalized_eigenvector (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : D0 f.val = partitionCandidateEigenvalue μ • f.val) (hN : macdonaldNormalization n f ≠ 0) :
    modifiedMacdonald μ = (macdonaldNormalization n f)⁻¹ • f.val := by
  with_unfolding_all
    let g : homogeneousSubmodule RationalFunction n := (macdonaldNormalization n f)⁻¹ • f
    have hg : modifiedMacdonaldConditions n μ g := by
      constructor
      · apply (D0SchurConditions_iff_eigenvalue n μ g).mpr
        change D0 ((macdonaldNormalization n f)⁻¹ • f.val) = _
        rw [map_smul, hf]
        simp only [g, Submodule.coe_smul, smul_smul, mul_comm]
      · change macdonaldNormalization n ((macdonaldNormalization n f)⁻¹ • f) = 1
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hN]
    exact (modifiedMacdonald_unique n μ g hg).symm

theorem modifiedMacdonald_indiscrete (n : ℕ) :
    modifiedMacdonald (Nat.Partition.indiscrete n) =
      geometricCompleteDenominator RationalFunction q n • parameterComplete 0 n := by
  with_unfolding_all
    have h := modifiedMacdonald_eq_normalized_eigenvector n (Nat.Partition.indiscrete n)
      (parameterCompleteHomogeneous 0 n) (D0_parameterComplete_row_candidate n)
      (oneAlphabet_parameterComplete_ne_zero 0 n)
    simpa only [macdonaldNormalization_apply, parameterCompleteHomogeneous,
      oneAlphabet_parameterComplete, inv_inv, q] using h

theorem modifiedMacdonald_conjugate_indiscrete (n : ℕ) :
    modifiedMacdonald (Nat.Partition.indiscrete n).conjugate =
      geometricCompleteDenominator RationalFunction t n • parameterComplete 1 n := by
  with_unfolding_all
    have h := modifiedMacdonald_eq_normalized_eigenvector n (Nat.Partition.indiscrete n).conjugate
      (parameterCompleteHomogeneous 1 n) (D0_parameterComplete_column_candidate n)
      (oneAlphabet_parameterComplete_ne_zero 1 n)
    simpa only [macdonaldNormalization_apply, parameterCompleteHomogeneous,
      oneAlphabet_parameterComplete, inv_inv, t] using h

@[simp] theorem modifiedMacdonald_zero (μ : Nat.Partition 0) : modifiedMacdonald μ = 1 := by
  have hμ : μ = Nat.Partition.indiscrete 0 := Nat.Partition.ext (by simp)
  rw [hμ, modifiedMacdonald_indiscrete]
  simp only [geometricCompleteDenominator, Finset.range_zero, Finset.prod_empty,
    parameterComplete_zero, one_smul]

end LeanSF.CoefficientField
