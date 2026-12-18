module

public import SymmetricFunctions.PartitionProducts

/-! Power-basis coordinates are the actual coefficients after the proved Newton coordinate inverse. -/

@[expose] public section

open Module

namespace LeanSF

theorem partitionExponent_injective (n : ℕ) :
    Function.Injective (partitionExponent : Nat.Partition n → ℕ →₀ ℕ) := by
  intro μ ν h
  exact (partitionExponentEquiv n).injective (Subtype.ext h)

namespace SymmetricFunction

theorem powerBasis_repr_eq_coeff (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (f : homogeneousSubmodule R n) (μ : Nat.Partition n) :
    (powerBasis R n).repr f μ = ((powerSumAlgEquiv R).symm f.val).coeff (partitionExponent μ) := by
  classical
  have heq : (powerBasis R n).coord μ =
      (MvPolynomial.lcoeff R (partitionExponent μ)).comp
        ((powerSumAlgEquiv R).symm.toLinearEquiv.toLinearMap.comp (homogeneousSubmodule R n).subtype) := by
    apply (powerBasis R n).ext
    intro ν
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    change (if ν = μ then 1 else 0) =
      ((powerSumAlgEquiv R).symm (powerBasis R n ν).val).coeff (partitionExponent μ)
    rw [powerBasis_coe, AlgEquiv.symm_apply_apply, MvPolynomial.coeff_monomial]
    simp only [(partitionExponent_injective n).eq_iff]
  exact DFunLike.congr_fun heq f

end SymmetricFunction
end LeanSF
