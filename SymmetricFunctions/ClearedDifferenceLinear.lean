module

public import SymmetricFunctions.ClearedDifferenceAction

/-! The genuine cleared difference action is a linear map over the coefficient ring. -/

@[expose] public section

namespace LeanSF.FiniteKernel

noncomputable def clearedDifferenceLinear (R : Type*) [CommRing R]
    {σ : Type*} [DecidableEq σ] (s : Finset σ) (a b : R) :
    Module.End R (MvPolynomial σ R) :=
  LinearMap.mulLeft R
      (MvPolynomial.C (b ^ s.card) * commonDifferenceDenominator s MvPolynomial.X) +
    ∑ i ∈ s, (LinearMap.mulLeft R
      (MvPolynomial.C (1 - b) * clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i)).comp
      (variableRescale i a).toLinearMap

@[simp] theorem clearedDifferenceLinear_apply (R : Type*) [CommRing R]
    {σ : Type*} [DecidableEq σ] (s : Finset σ) (a b : R) (P : MvPolynomial σ R) :
    clearedDifferenceLinear R s a b P = clearedDifferenceAction R s a b P := by
  simp only [clearedDifferenceLinear, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    clearedDifferenceAction, mul_assoc]

end LeanSF.FiniteKernel
