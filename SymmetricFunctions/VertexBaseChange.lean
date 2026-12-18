module

public import SymmetricFunctions.AlphabetBaseChange
public import SymmetricFunctions.CoefficientContractNaturality
public import SymmetricFunctions.VertexLaurent

/-! Every actual integer vertex mode commutes with coefficient extension and transported unit weights. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientBaseChange_signedElementaryInt (k : ℤ) :
    coefficientBaseChange R S (signedElementaryInt R k) = signedElementaryInt S k := by
  by_cases hk : 0 ≤ k
  · rw [signedElementaryInt, ite_eq_left hk, coefficientBaseChange_smul, coefficientBaseChange_elementary]
    simp only [map_pow, map_neg, map_one]
    exact (ite_eq_left hk).symm
  · rw [signedElementaryInt_of_neg R (not_le.mp hk), map_zero,
      signedElementaryInt_of_neg S (not_le.mp hk)]

theorem coefficientBaseChange_vertexExteriorSeries :
    PowerSeries.map (coefficientBaseChange R S).toRingHom (vertexExteriorSeries R) = vertexExteriorSeries S := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk]
  change coefficientBaseChange R S ((-1 : R) ^ n • elementary R n) = (-1 : S) ^ n • elementary S n
  rw [coefficientBaseChange_smul, coefficientBaseChange_elementary]
  simp only [map_pow, map_neg, map_one]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem coefficientBaseChange_vertexOperator (a : ℕ+ → Rˣ) (k : ℤ) (f : SymmetricFunction R) :
    coefficientBaseChange R S (vertexOperator R a k f) =
      vertexOperator S (coefficientWeights R S a) k (coefficientBaseChange R S f) := by
  rw [vertexOperator_apply, polynomialCoefficientContract_map,
    coefficientBaseChange_addScaledAlphabet, vertexOperator_apply]
  rw [polynomialCoefficientContract_eq_sum R (SymmetricFunction S),
    polynomialCoefficientContract_eq_sum S (SymmetricFunction S)]
  apply Finset.sum_congr rfl
  intro r _
  rw [coefficientBaseChange_signedElementaryInt]

end LeanSF.SymmetricFunction
