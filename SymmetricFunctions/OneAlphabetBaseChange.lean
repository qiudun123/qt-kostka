module

public import SymmetricFunctions.OneAlphabet
public import SymmetricFunctions.CoefficientBaseChange
public import SymmetricFunctions.PowerSumCoordinates

/-! The actual single-letter evaluation commutes with coefficient specialization. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

@[simp] theorem oneAlphabet_powerSum (R : Type*) [CommRing R] (k : ℕ+) :
    oneAlphabet R (powerSum R k) = 1 := oneAlphabet_powerSumAux R k k.property

theorem oneAlphabet_mapCoefficients {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R]
    (φ : R →+* S) (f : SymmetricFunction R) :
    φ (oneAlphabet R f) = oneAlphabet S (mapCoefficients φ f) := by
  let : Algebra R S := φ.toAlgebra
  have h : (Algebra.ofId R S).comp (oneAlphabet R) =
      ((oneAlphabet S).restrictScalars R).comp (coefficientBaseChange R S) := by
    apply power_algHom_ext
    intro k
    change algebraMap R S (oneAlphabet R (powerSum R k)) =
      oneAlphabet S (coefficientBaseChange R S (powerSum R k))
    rw [coefficientBaseChange_powerSum, oneAlphabet_powerSum, oneAlphabet_powerSum, map_one]
  exact DFunLike.congr_fun h f

end LeanSF.SymmetricFunction
