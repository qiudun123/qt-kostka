module

public import SymmetricFunctions.CoefficientBaseChange
public import SymmetricFunctions.Omega

/-! The actual integral omega involution commutes with coefficient extension. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientBaseChange_omega (f : SymmetricFunction R) :
    coefficientBaseChange R S (omega R f) = omega S (coefficientBaseChange R S f) := by
  have h : (coefficientBaseChange R S).comp (omega R).toAlgHom =
      ((omega S).toAlgHom.restrictScalars R).comp (coefficientBaseChange R S) := by
    apply MvPolynomial.algHom_ext
    intro n
    change coefficientBaseChange R S (omega R (elementary R (n + 1))) =
      omega S (coefficientBaseChange R S (elementary R (n + 1)))
    rw [omega_elementary, coefficientBaseChange_complete, coefficientBaseChange_elementary,
      omega_elementary]
  exact DFunLike.congr_fun h f

theorem coefficientBaseChange_omega_symm (f : SymmetricFunction R) :
    coefficientBaseChange R S ((omega R).symm f) = (omega S).symm (coefficientBaseChange R S f) := by
  rw [omega_symm, omega_symm, coefficientBaseChange_omega]

end LeanSF.SymmetricFunction
