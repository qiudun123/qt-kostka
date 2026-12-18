module

public import SymmetricFunctions.ClearedDifferenceWeights
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Actual polynomial common denominators and cleared weights evaluate to their scalar-node counterparts. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [DecidableEq σ]

theorem aeval_commonDifferenceDenominator (u : σ → S) (s : Finset σ) :
    MvPolynomial.aeval u (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)) =
      commonDifferenceDenominator s u := by
  have h := map_commonDifferenceDenominator (MvPolynomial.aeval (R := R) u).toRingHom s
    (MvPolynomial.X : σ → MvPolynomial σ R)
  change MvPolynomial.aeval u (commonDifferenceDenominator s MvPolynomial.X) =
    commonDifferenceDenominator s (fun j => MvPolynomial.aeval u (MvPolynomial.X j)) at h
  simpa only [MvPolynomial.aeval_X] using h

theorem aeval_clearedDifferenceWeight (u : σ → S) (s : Finset σ) (b : R) (i : σ) :
    MvPolynomial.aeval u (clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i) =
      clearedDifferenceWeight s u (algebraMap R S b) i := by
  have h := map_clearedDifferenceWeight (MvPolynomial.aeval (R := R) u).toRingHom s
    (MvPolynomial.X : σ → MvPolynomial σ R) (MvPolynomial.C b) i
  change MvPolynomial.aeval u (clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i) =
    clearedDifferenceWeight s (fun j => MvPolynomial.aeval u (MvPolynomial.X j))
      (MvPolynomial.aeval u (MvPolynomial.C b)) i at h
  simpa only [MvPolynomial.aeval_X, MvPolynomial.aeval_C] using h

end LeanSF.FiniteKernel
