module

public import SymmetricFunctions.HomogeneousSpecialization
public import SymmetricFunctions.MonomialBasis
public import SymmetricFunctions.SchurBasis
public import SymmetricFunctions.SchurSemantics

/-! Homogeneous specialization as a genuine polynomial-valued linear map, with the faithful degree bound. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def homogeneousPolynomialSpecialize (R : Type*) [CommSemiring R] (N n : ℕ) :
    homogeneousSubmodule R n →ₗ[R] MvPolynomial (Fin N) R :=
  ((MvPolynomial.symmetricSubalgebra (Fin N) R).val.toLinearMap.comp
    (specialize R N).toLinearMap).comp (homogeneousSubmodule R n).subtype

@[simp] theorem homogeneousPolynomialSpecialize_apply (R : Type*) [CommSemiring R] (N n : ℕ)
    (f : homogeneousSubmodule R n) :
    homogeneousPolynomialSpecialize R N n f = (specialize R N f.val).val := rfl

theorem homogeneousPolynomialSpecialize_injective (R : Type*) [CommRing R]
    {N n : ℕ} (hnN : n ≤ N) : Function.Injective (homogeneousPolynomialSpecialize R N n) := by
  intro f g h
  apply homogeneousSpecialize_injective R hnN
  apply Subtype.ext
  exact Subtype.ext h

@[simp] theorem homogeneousPolynomialSpecialize_monomialBasis (R : Type*) [CommRing R]
    (N n : ℕ) (μ : Nat.Partition n) :
    homogeneousPolynomialSpecialize R N n (monomialBasis R n μ) = MvPolynomial.msymm (Fin N) R μ := by
  rw [homogeneousPolynomialSpecialize_apply, monomialBasis_coe, specialize_monomialSymmetric]

@[simp] theorem homogeneousPolynomialSpecialize_schurBasis (R : Type*) [CommRing R]
    (N n : ℕ) (μ : Nat.Partition n) :
    homogeneousPolynomialSpecialize R N n (schurBasis R n μ) = finiteSchur R N μ := by
  rw [homogeneousPolynomialSpecialize_apply, schurBasis_coe, specialize_schur]

end LeanSF.SymmetricFunction
