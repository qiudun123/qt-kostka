module

public import SymmetricFunctions.ReciprocalFractionProjectors

/-! The actual original D0 monic vectors have nonzero classical normalization for every partition; the genuine three modified-Macdonald conditions have a unique solution. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem macdonaldNormalization_monic_ne_zero (n : ℕ) (μ : Nat.Partition n) :
    macdonaldNormalization n (D0MonicEigenbasis n μ) ≠ 0 := by
  obtain ⟨ν, hν⟩ := reciprocalClearedNormalization_exists_completeBasis n μ
  exact macdonaldNormalization_monic_ne_zero_of_reciprocalWitness n μ
    (completeBasis (LaurentPolynomial ℚ) n ν) hν

theorem modifiedMacdonaldConditions_existsUnique (n : ℕ) (μ : Nat.Partition n) :
    ∃! f : homogeneousSubmodule RationalFunction n, modifiedMacdonaldConditions n μ f :=
  (modifiedMacdonaldConditions_existsUnique_iff n μ).mpr (macdonaldNormalization_monic_ne_zero n μ)

end LeanSF.CoefficientField
