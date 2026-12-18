module

public import SymmetricFunctions.ThetaSeries
public import SymmetricFunctions.D0Operator
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Exact reductions of classical Theta bridges to Pi intertwining and one conjugation. -/

public section

namespace LeanSF.CoefficientField.ThetaBridgeReductions

open SymmetricFunction

theorem divideM_elementary_one :
    divideM (elementary RationalFunction 1) = M⁻¹ • elementary RationalFunction 1 := by
  have h := divideM_powerSum 1
  simpa only [powerSum_one, plethysticDenominator, PNat.val_ofNat, pow_one, M] using h

theorem scaled_theta_one (f : Symmetric)
    (hf : zeroAlphabet RationalFunction f = 0) :
    M • thetaElementary 1 f =
      macdonaldPi (elementary RationalFunction 1 * macdonaldPi.symm f) := by
  rw [thetaElementary, theta_of_zeroAlphabet_eq_zero _ _ hf,
    divideM_elementary_one, smul_mul_assoc, map_smul, smul_smul,
    mul_inv_cancel₀ M_ne_zero, one_smul]

theorem theta_one_iff_pi_intertwining :
    (∀ f : Symmetric, zeroAlphabet RationalFunction f = 0 →
      M • thetaElementary 1 f = elementary RationalFunction 1 * f + macdonaldD 1 f) ↔
    (∀ g : Symmetric, zeroAlphabet RationalFunction g = 0 →
      macdonaldPi (elementary RationalFunction 1 * g) =
        elementary RationalFunction 1 * macdonaldPi g + macdonaldD 1 (macdonaldPi g)) := by
  constructor
  · intro h g hg
    have hf : zeroAlphabet RationalFunction (macdonaldPi g) = 0 := by
      rw [zeroAlphabet_macdonaldPi, hg]
    have hh := h (macdonaldPi g) hf
    rw [scaled_theta_one _ hf, LinearEquiv.symm_apply_apply] at hh
    exact hh
  · intro h f hf
    rw [scaled_theta_one _ hf]
    have hg : zeroAlphabet RationalFunction (macdonaldPi.symm f) = 0 := by
      rw [zeroAlphabet_macdonaldPi_symm, hf]
    simpa only [LinearEquiv.apply_symm_apply] using h (macdonaldPi.symm f) hg

theorem theta_triple_on_row (j m k l : ℕ) (hj : 0 < j) :
    thetaElementary l (thetaElementary k
      (thetaComplete m (modifiedMacdonald (Nat.Partition.indiscrete j)))) =
    macdonaldPi
      (divideM (elementary RationalFunction l * elementary RationalFunction k *
        complete RationalFunction m) *
        macdonaldPi.symm (modifiedMacdonald (Nat.Partition.indiscrete j))) := by
  change theta (elementary RationalFunction l)
    (theta (elementary RationalFunction k)
      (theta (complete RationalFunction m) _)) = _
  rw [theta_comp, theta_comp]
  exact theta_of_isHomogeneous_pos _
    (modifiedMacdonald_isHomogeneous (Nat.Partition.indiscrete j)) hj


end LeanSF.CoefficientField.ThetaBridgeReductions
