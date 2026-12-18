module

public import SymmetricFunctions.DirectWeightedAlphabet
public import SymmetricFunctions.PowerScale

/-! Actual power-sum scaling intertwines direct alphabet translations with arbitrary weights. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem powerScale_directAddWeightedAlphabet (R : Type*) [CommRing R] [Algebra ℚ R]
    (a b : ℕ+ → R) (f : SymmetricFunction R) :
    Polynomial.mapAlgHom (powerScale R a)
      (directAddWeightedAlphabet R (fun j => a j * b j) f) =
    directAddWeightedAlphabet R b (powerScale R a f) := by
  have h : (Polynomial.mapAlgHom (powerScale R a)).comp
      (directAddWeightedAlphabet R (fun j => a j * b j)) =
      (directAddWeightedAlphabet R b).comp (powerScale R a) := by
    apply power_algHom_ext
    intro j
    change Polynomial.mapAlgHom (powerScale R a)
      (directAddWeightedAlphabet R (fun k => a k * b k) (powerSum R j)) =
      directAddWeightedAlphabet R b (powerScale R a (powerSum R j))
    rw [directAddWeightedAlphabet_powerSum, map_add, map_smul, powerScale_powerSum,
      map_smul, directAddWeightedAlphabet_powerSum, smul_add, smul_smul]
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, AlgHom.coe_toRingHom, powerScale_powerSum, Polynomial.smul_C]
  exact DFunLike.congr_fun h f

end LeanSF.SymmetricFunction
