module

public import SymmetricFunctions.AlphabetBaseChange

/-! Direct power-sum alphabet translation with arbitrary weights, without assuming they are units. The previous unit construction is recovered exactly. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def directAddWeightedAlphabet (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) : SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  powerEvaluationInto R (Polynomial (SymmetricFunction R)) (fun k => Polynomial.C (powerSum R k) +
    a k • (Polynomial.X ^ (k : ℕ) : Polynomial (SymmetricFunction R)))

@[simp] theorem directAddWeightedAlphabet_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (k : ℕ+) :
    directAddWeightedAlphabet R a (powerSum R k) =
      Polynomial.C (powerSum R k) + a k • (Polynomial.X ^ (k : ℕ) : Polynomial (SymmetricFunction R)) :=
  powerEvaluationInto_powerSum R _ _ k

theorem directAddWeightedAlphabet_units (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) : directAddWeightedAlphabet R (fun k => (a k : R)) = addScaledAlphabet R a := by
  apply power_algHom_ext
  intro k
  rw [directAddWeightedAlphabet_powerSum, addScaledAlphabet_powerSum]

theorem coefficientBaseChange_directAddWeightedAlphabet (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra ℚ R] [Algebra ℚ S]
    (a : ℕ+ → R) (f : SymmetricFunction R) :
    Polynomial.mapAlgHom (coefficientBaseChange R S) (directAddWeightedAlphabet R a f) =
      directAddWeightedAlphabet S (fun k => algebraMap R S (a k)) (coefficientBaseChange R S f) := by
  have h : (Polynomial.mapAlgHom (coefficientBaseChange R S)).comp (directAddWeightedAlphabet R a) =
      ((directAddWeightedAlphabet S (fun k => algebraMap R S (a k))).restrictScalars R).comp
        (coefficientBaseChange R S) := by
    apply power_algHom_ext
    intro k
    change Polynomial.mapAlgHom (coefficientBaseChange R S) (directAddWeightedAlphabet R a (powerSum R k)) =
      directAddWeightedAlphabet S (fun k => algebraMap R S (a k)) (coefficientBaseChange R S (powerSum R k))
    rw [directAddWeightedAlphabet_powerSum, coefficientBaseChange_powerSum,
      directAddWeightedAlphabet_powerSum, map_add, polynomialBaseChange_smul]
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    change Polynomial.C (coefficientBaseChange R S (powerSum R k)) +
      algebraMap R S (a k) • Polynomial.X ^ (k : ℕ) = _
    rw [coefficientBaseChange_powerSum]
  exact DFunLike.congr_fun h f

end LeanSF.SymmetricFunction
