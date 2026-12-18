module

public import SymmetricFunctions.ModifiedMacdonaldSpectral
public import SymmetricFunctions.ModifiedMacdonaldStar
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Genuine full-space classical star orthogonality makes every actual spectral multiplier star self-adjoint. -/

public section

namespace LeanSF.CoefficientField

theorem modifiedMacdonaldGlobalBasis_star_orthogonal
    (μ ν : Σ n, Nat.Partition n) (hμν : μ ≠ ν) :
    starForm (modifiedMacdonaldGlobalBasis μ) (modifiedMacdonaldGlobalBasis ν) = 0 := by
  rcases μ with ⟨m, μ⟩
  rcases ν with ⟨n, ν⟩
  rw [modifiedMacdonaldGlobalBasis_apply, modifiedMacdonaldGlobalBasis_apply]
  by_cases hmn : m = n
  · subst n
    have h : μ ≠ ν := by
      intro he
      subst ν
      exact hμν rfl
    rw [modifiedMacdonald_starForm_same_degree, ite_eq_right h]
  · exact modifiedMacdonald_starForm_different_degree hmn μ ν

theorem modifiedMacdonaldSpectral_star_adjoint
    (a : (Σ n, Nat.Partition n) → RationalFunction) (f g : Symmetric) :
    starForm (modifiedMacdonaldSpectral a f) g = starForm f (modifiedMacdonaldSpectral a g) := by
  with_unfolding_all
    exact basisDiagonalOperator_adjoint modifiedMacdonaldGlobalBasis starForm
      modifiedMacdonaldGlobalBasis_star_orthogonal a f g

end LeanSF.CoefficientField
