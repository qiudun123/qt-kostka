module

public import SymmetricFunctions.MonomialBasis
public import SymmetricFunctions.Coefficients

/-! Monomial bases commute with coefficient changes and have alphabet-independent coordinates. -/

@[expose] public section

open Module

namespace LeanSF

theorem map_msymm {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.map φ (MvPolynomial.msymm σ R μ) = MvPolynomial.msymm σ S μ := by
  rw [msymm_eq_sum_monomial, msymm_eq_sum_monomial, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.map_monomial, map_one]

namespace SymmetricFunction

theorem mapCoefficients_monomialSymmetric {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (μ : Nat.Partition n) :
    mapCoefficients φ (monomialSymmetric R μ) = monomialSymmetric S μ := by
  apply (eq_iff_specialize S _ _).mpr
  intro N
  apply Subtype.ext
  rw [specialize_mapCoefficients, specialize_monomialSymmetric, map_msymm,
    specialize_monomialSymmetric]

theorem monomialSymmetric_zero (R : Type*) [CommRing R] (μ : Nat.Partition 0) :
    monomialSymmetric R μ = 1 := by
  have hμ : μ = Nat.Partition.indiscrete 0 := Nat.Partition.ext (by simp)
  apply (eq_iff_specialize R _ _).mpr
  intro N
  apply Subtype.ext
  rw [specialize_monomialSymmetric, hμ, MvPolynomial.msymm_zero, map_one]
  rfl

theorem monomialBasis_repr_specialize (R : Type*) [CommRing R] (N n : ℕ) (hnN : n ≤ N)
    (f : homogeneousSubmodule R n) (μ : Nat.Partition n) :
    (monomialBasis R n).repr f μ =
      (specialize R N f.val).val.coeff (partitionAlphabetSym N μ hnN).val.toFinsupp := by
  classical
  have heq : (monomialBasis R n).coord μ =
      (finiteMonomialCoefficient R N n hnN μ).comp (homogeneousSpecialize R N n) := by
    apply (monomialBasis R n).ext
    intro ν
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    change (if ν = μ then 1 else 0) =
      (specialize R N (monomialBasis R n ν).val).val.coeff
        (partitionAlphabetSym N μ hnN).val.toFinsupp
    rw [monomialBasis_coe, specialize_monomialSymmetric, coeff_msymm_of_sym,
      partitionAlphabetSym_shape]
    simp only [eq_comm]
  exact DFunLike.congr_fun heq f

end SymmetricFunction
end LeanSF
