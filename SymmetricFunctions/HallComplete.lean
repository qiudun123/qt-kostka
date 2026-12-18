module

public import SymmetricFunctions.HallPairing
public import SymmetricFunctions.CompletePowerCoefficients
public import SymmetricFunctions.PowerBasisCoefficients
public import SymmetricFunctions.DiagonalPairingCoefficients
public import SymmetricFunctions.OneAlphabet

/-! Explicit h_n power expansion and its concrete Hall evaluation functional. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def homogeneousComplete (R : Type*) [CommRing R] (n : ℕ) : homogeneousSubmodule R n :=
  ⟨complete R n, complete_isHomogeneous R n⟩

theorem powerBasis_repr_homogeneousComplete (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (μ : Nat.Partition n) :
    (powerBasis R n).repr (homogeneousComplete R n) μ = algebraMap ℚ R (partitionZ μ : ℚ)⁻¹ := by
  rw [powerBasis_repr_eq_coeff]
  exact completeInPowerCoordinates_coeff_partition R μ

theorem complete_eq_sum_powerProduct (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    complete R n = ∑ μ : Nat.Partition n, algebraMap ℚ R (partitionZ μ : ℚ)⁻¹ • powerProduct R μ := by
  have h := congrArg Subtype.val ((powerBasis R n).sum_repr (homogeneousComplete R n))
  simp only [Submodule.coe_sum, Submodule.coe_smul, powerBasis_eq_product,
    powerBasis_repr_homogeneousComplete] at h
  exact h.symm

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem hallPairing_complete_powerBasis (n : ℕ) (μ : Nat.Partition n) :
    hallPairing n (homogeneousComplete RationalFunction n) (powerBasis RationalFunction n μ) = 1 := by
  rw [hallPairing, diagonalPairing_right_basis, powerBasis_repr_homogeneousComplete]
  change algebraMap ℚ RationalFunction (partitionZ μ : ℚ)⁻¹ * (partitionZ μ : RationalFunction) = 1
  rw [map_inv₀, map_natCast]
  exact inv_mul_cancel₀ (hallNorm_ne_zero μ)

theorem hallPairing_complete (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    hallPairing n (homogeneousComplete RationalFunction n) f = oneAlphabet RationalFunction f.val := by
  have heq : hallPairing n (homogeneousComplete RationalFunction n) =
      (oneAlphabet RationalFunction).toLinearMap.comp (homogeneousSubmodule RationalFunction n).subtype := by
    apply (powerBasis RationalFunction n).ext
    intro μ
    rw [hallPairing_complete_powerBasis]
    change 1 = oneAlphabet RationalFunction (powerBasis RationalFunction n μ).val
    rw [powerBasis_eq_product, oneAlphabet_powerProduct]
  exact DFunLike.congr_fun heq f

end LeanSF.CoefficientField
