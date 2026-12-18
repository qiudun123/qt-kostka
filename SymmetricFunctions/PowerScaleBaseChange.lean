module

public import SymmetricFunctions.CoefficientBaseChange
public import SymmetricFunctions.PowerScale

/-! Actual power-sum scaling and both directions of unit scaling commute with coefficient extension. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] [Algebra R S]

theorem coefficientBaseChange_powerScale (a : ℕ+ → R) (f : SymmetricFunction R) :
    coefficientBaseChange R S (powerScale R a f) =
      powerScale S (fun n => algebraMap R S (a n)) (coefficientBaseChange R S f) := by
  have h : (coefficientBaseChange R S).comp (powerScale R a) =
      ((powerScale S (fun n => algebraMap R S (a n))).restrictScalars R).comp
        (coefficientBaseChange R S) := by
    apply power_algHom_ext
    intro n
    simp only [AlgHom.comp_apply, powerScale_powerSum, coefficientBaseChange_smul,
      coefficientBaseChange_powerSum]
    exact (powerScale_powerSum S (fun n => algebraMap R S (a n)) n).symm
  exact DFunLike.congr_fun h f

theorem coefficientBaseChange_powerScaleEquiv (a : ℕ+ → Rˣ) (f : SymmetricFunction R) :
    coefficientBaseChange R S (powerScaleEquiv R a f) =
      powerScaleEquiv S (coefficientWeights R S a) (coefficientBaseChange R S f) := by
  exact coefficientBaseChange_powerScale R S (fun n => (a n : R)) f

theorem coefficientBaseChange_powerScaleEquiv_symm (a : ℕ+ → Rˣ) (f : SymmetricFunction R) :
    coefficientBaseChange R S ((powerScaleEquiv R a).symm f) =
      (powerScaleEquiv S (coefficientWeights R S a)).symm (coefficientBaseChange R S f) := by
  exact coefficientBaseChange_powerScale R S (fun n => (((a n)⁻¹ : Rˣ) : R)) f

end LeanSF.SymmetricFunction
