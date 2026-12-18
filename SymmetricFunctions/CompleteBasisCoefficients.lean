module

public import SymmetricFunctions.CompleteBasis
public import SymmetricFunctions.PowerBasisCoefficients

/-! Elementary and complete basis coordinates are actual polynomial coefficients. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

theorem elementaryBasis_repr_eq_coeff (R : Type*) [CommSemiring R] (n : ℕ)
    (f : homogeneousSubmodule R n) (μ : Nat.Partition n) :
    (elementaryBasis R n).repr f μ = f.val.coeff (partitionExponent μ) := by
  classical
  have heq : (elementaryBasis R n).coord μ =
      (MvPolynomial.lcoeff R (partitionExponent μ)).comp (homogeneousSubmodule R n).subtype := by
    apply (elementaryBasis R n).ext
    intro ν
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    change (if ν = μ then 1 else 0) = (elementaryBasis R n ν).val.coeff (partitionExponent μ)
    rw [elementaryBasis_coe, MvPolynomial.coeff_monomial]
    simp only [(partitionExponent_injective n).eq_iff]
  exact DFunLike.congr_fun heq f

theorem completeBasis_repr_eq_coeff (R : Type*) [CommRing R] (n : ℕ)
    (f : homogeneousSubmodule R n) (μ : Nat.Partition n) :
    (completeBasis R n).repr f μ = (omega R f.val).coeff (partitionExponent μ) := by
  classical
  have heq : (completeBasis R n).coord μ =
      (MvPolynomial.lcoeff R (partitionExponent μ)).comp
        ((omega R).toLinearEquiv.toLinearMap.comp (homogeneousSubmodule R n).subtype) := by
    apply (completeBasis R n).ext
    intro ν
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    change (if ν = μ then 1 else 0) = (omega R (completeBasis R n ν).val).coeff (partitionExponent μ)
    rw [completeBasis_eq_product, omega_completeProduct, elementaryProduct_eq_monomial,
      MvPolynomial.coeff_monomial]
    simp only [(partitionExponent_injective n).eq_iff]
  exact DFunLike.congr_fun heq f

end LeanSF.SymmetricFunction
