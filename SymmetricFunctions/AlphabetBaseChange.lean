module

public import SymmetricFunctions.PowerScaleBaseChange
public import SymmetricFunctions.AddScaledAlphabet

/-! Actual auxiliary alphabet additions commute with coefficient base change. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

theorem polynomialBaseChange_smul (r : R) (P : Polynomial (SymmetricFunction R)) :
    Polynomial.mapAlgHom (coefficientBaseChange R S) (r • P) =
      algebraMap R S r • Polynomial.mapAlgHom (coefficientBaseChange R S) P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_mapAlgHom_apply, Polynomial.coeff_smul, Polynomial.coeff_smul,
    Polynomial.coeff_mapAlgHom_apply, coefficientBaseChange_smul]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem coefficientBaseChange_addOneAlphabet (f : SymmetricFunction R) :
    Polynomial.mapAlgHom (coefficientBaseChange R S) (addOneAlphabet R f) =
      addOneAlphabet S (coefficientBaseChange R S f) := by
  have h : (Polynomial.mapAlgHom (coefficientBaseChange R S)).comp (addOneAlphabet R) =
      ((addOneAlphabet S).restrictScalars R).comp (coefficientBaseChange R S) := by
    apply power_algHom_ext
    intro n
    change Polynomial.mapAlgHom (coefficientBaseChange R S) (addOneAlphabet R (powerSum R n)) =
      addOneAlphabet S (coefficientBaseChange R S (powerSum R n))
    rw [addOneAlphabet_powerSum, coefficientBaseChange_powerSum, addOneAlphabet_powerSum, map_add]
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    change Polynomial.C (coefficientBaseChange R S (powerSum R n)) + Polynomial.X ^ (n : ℕ) = _
    rw [coefficientBaseChange_powerSum]
  exact DFunLike.congr_fun h f

theorem coefficientBaseChange_addScaledAlphabet (a : ℕ+ → Rˣ) (f : SymmetricFunction R) :
    Polynomial.mapAlgHom (coefficientBaseChange R S) (addScaledAlphabet R a f) =
      addScaledAlphabet S (coefficientWeights R S a) (coefficientBaseChange R S f) := by
  have h : (Polynomial.mapAlgHom (coefficientBaseChange R S)).comp (addScaledAlphabet R a) =
      ((addScaledAlphabet S (coefficientWeights R S a)).restrictScalars R).comp
        (coefficientBaseChange R S) := by
    apply power_algHom_ext
    intro n
    change Polynomial.mapAlgHom (coefficientBaseChange R S) (addScaledAlphabet R a (powerSum R n)) =
      addScaledAlphabet S (coefficientWeights R S a) (coefficientBaseChange R S (powerSum R n))
    rw [addScaledAlphabet_powerSum, coefficientBaseChange_powerSum, addScaledAlphabet_powerSum,
      map_add, polynomialBaseChange_smul]
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    change Polynomial.C (coefficientBaseChange R S (powerSum R n)) +
      algebraMap R S (a n : R) • Polynomial.X ^ (n : ℕ) =
        Polynomial.C (powerSum S n) + algebraMap R S (a n : R) • Polynomial.X ^ (n : ℕ)
    rw [coefficientBaseChange_powerSum]
  exact DFunLike.congr_fun h f

end LeanSF.SymmetricFunction
