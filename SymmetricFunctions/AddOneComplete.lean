module

public import SymmetricFunctions.AddOneAlphabet
public import SymmetricFunctions.PerpComplete

/-! The actual auxiliary-letter translation of a complete symmetric function is its finite convolution. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem coeff_addOneAlphabet_complete (R : Type*) [CommRing R] [Algebra ℚ R] (n r : ℕ) :
    (addOneAlphabet R (complete R n)).coeff r = if r ≤ n then complete R (n - r) else 0 := by
  rw [← perp_complete_eq_addOneCoefficient, perp_homogeneous_complete R (complete_isHomogeneous R r),
    oneAlphabet_complete, one_smul]

theorem addOneAlphabet_complete (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    addOneAlphabet R (complete R n) =
      ∑ r ∈ Finset.range (n + 1), Polynomial.C (complete R (n - r)) * Polynomial.X ^ r := by
  classical
  apply Polynomial.ext
  intro r
  simp [coeff_addOneAlphabet_complete, Polynomial.finsetSum_coeff]

end LeanSF.SymmetricFunction
