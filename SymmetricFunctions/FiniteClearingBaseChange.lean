module

public import SymmetricFunctions.ClearedDifferenceAction

/-! The genuine polynomial clearing action commutes with arbitrary coefficient-ring maps. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ]

theorem map_variableRescale (φ : R →+* S) (j : σ) (a : R) (P : MvPolynomial σ R) :
    MvPolynomial.map φ (variableRescale j a P) =
      variableRescale j (φ a) (MvPolynomial.map φ P) := by
  change MvPolynomial.map φ (MvPolynomial.eval₂ MvPolynomial.C
      (Function.update MvPolynomial.X j (MvPolynomial.C a * MvPolynomial.X j)) P) =
    MvPolynomial.eval₂ MvPolynomial.C
      (Function.update MvPolynomial.X j (MvPolynomial.C (φ a) * MvPolynomial.X j))
      (MvPolynomial.map φ P)
  rw [MvPolynomial.map_eval₂]
  apply congrArg (fun u : σ → MvPolynomial σ S =>
    MvPolynomial.eval₂ MvPolynomial.C u (MvPolynomial.map φ P))
  funext i
  by_cases hi : i = j
  · subst i
    simp only [Function.comp_apply, Function.update_self, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  · simp only [Function.comp_apply, Function.update_of_ne hi, MvPolynomial.map_X]

theorem map_commonDifferenceDenominator_X (φ : R →+* S) (s : Finset σ) :
    MvPolynomial.map φ (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)) =
      commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ S) := by
  simpa only [MvPolynomial.map_X] using
    map_commonDifferenceDenominator (MvPolynomial.map φ) s (MvPolynomial.X : σ → MvPolynomial σ R)

theorem map_clearedDifferenceWeight_X (φ : R →+* S) (s : Finset σ) (b : R) (i : σ) :
    MvPolynomial.map φ (clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i) =
      clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C (φ b)) i := by
  simpa only [MvPolynomial.map_X, MvPolynomial.map_C] using
    map_clearedDifferenceWeight (MvPolynomial.map φ) s (MvPolynomial.X : σ → MvPolynomial σ R)
      (MvPolynomial.C b) i

theorem map_clearedDifferenceAction (φ : R →+* S) (s : Finset σ) (a b : R) (P : MvPolynomial σ R) :
    MvPolynomial.map φ (clearedDifferenceAction R s a b P) =
      clearedDifferenceAction S s (φ a) (φ b) (MvPolynomial.map φ P) := by
  simp only [clearedDifferenceAction, map_add, map_mul, map_sum, MvPolynomial.map_C,
    map_pow, map_sub, map_one, map_commonDifferenceDenominator_X,
    map_clearedDifferenceWeight_X, map_variableRescale]

end LeanSF.FiniteKernel
