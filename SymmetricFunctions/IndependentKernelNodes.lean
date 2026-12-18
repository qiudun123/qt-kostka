module

public import SymmetricFunctions.FiniteKernelPartialFractions
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Concrete independent nodes discharge all distinctness assumptions in the finite partial fractions. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K ι : Type*} [CommRing K] [IsDomain K]

noncomputable def independentNode (K : Type*) [CommRing K] [IsDomain K] (i : ι) :
    FractionRing (MvPolynomial ι K) :=
  algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (MvPolynomial.X i)

theorem independentNode_injective : Function.Injective (independentNode K : ι → _) :=
  (IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))).comp
    MvPolynomial.X_injective

theorem independentNode_ne_zero (i : ι) : independentNode K i ≠ 0 := by
  intro h
  apply MvPolynomial.X_ne_zero (R := K) i
  apply IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  simpa only [independentNode, map_zero] using h

theorem independentNode_sub_ne_zero {i j : ι} (hij : i ≠ j) :
    independentNode K i - independentNode K j ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (independentNode_injective h))

theorem independentNode_partial_fractions [DecidableEq ι]
    (s : Finset ι) (b : FractionRing (MvPolynomial ι K)) :
    Lagrange.nodal s (fun j => b * independentNode K j) = Lagrange.nodal s (independentNode K) +
      ∑ i ∈ s, Polynomial.C ((1 - b) * independentNode K i * differenceWeight s (independentNode K) b i) *
        Lagrange.nodal (s.erase i) (independentNode K) :=
  nodal_difference_partial_fractions s (independentNode K) b independentNode_injective.injOn

end LeanSF.FiniteKernel
