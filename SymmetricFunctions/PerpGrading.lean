module

public import SymmetricFunctions.HallPerp

/-! A degree-d multiplication adjoint lowers homogeneous degree by d and kills lower degrees. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem powerMonomialPerp_isWeightedHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ →₀ ℕ) {g : MvPolynomial ℕ R} {e : ℕ} (hg : g.IsWeightedHomogeneous Nat.succ e) :
    (powerMonomialPerp R a g).IsWeightedHomogeneous Nat.succ (e - Finsupp.weight Nat.succ a) := by
  classical
  induction hg using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial t r ht =>
    have hm : MvPolynomial.monomial t r = r • MvPolynomial.monomial t (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, powerMonomialPerp_monomial]
    by_cases hat : a ≤ t
    · rw [ite_eq_left hat]
      apply (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ _).smul_mem
      apply (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ _).smul_mem
      apply MvPolynomial.isWeightedHomogeneous_monomial
      have h := congrArg (Finsupp.weight Nat.succ) (tsub_add_cancel_of_le hat)
      simp only [map_add] at h
      omega
    · rw [ite_eq_right hat, smul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _

theorem powerMonomialPerp_eq_zero_of_degree_lt (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ →₀ ℕ) {g : MvPolynomial ℕ R} {e : ℕ} (hg : g.IsWeightedHomogeneous Nat.succ e)
    (he : e < Finsupp.weight Nat.succ a) : powerMonomialPerp R a g = 0 := by
  classical
  induction hg using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact map_zero _
  | add p q hp hq ihp ihq => rw [map_add, ihp, ihq, add_zero]
  | monomial t r ht =>
    have hm : MvPolynomial.monomial t r = r • MvPolynomial.monomial t (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hnot : ¬a ≤ t := by
      intro hat
      have h := congrArg (Finsupp.weight Nat.succ) (tsub_add_cancel_of_le hat)
      simp only [map_add] at h
      omega
    rw [hm, map_smul, powerMonomialPerp_monomial, ite_eq_right hnot, smul_zero]

theorem powerCoordinatePerp_isWeightedHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f g : MvPolynomial ℕ R} {d e : ℕ} (hf : f.IsWeightedHomogeneous Nat.succ d)
    (hg : g.IsWeightedHomogeneous Nat.succ e) :
    (powerCoordinatePerp R f g).IsWeightedHomogeneous Nat.succ (e - d) := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    simpa only [map_zero, LinearMap.zero_apply] using MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _
  | add p q hp hq ihp ihq => simpa only [map_add, LinearMap.add_apply] using ihp.add ihq
  | monomial a r ha =>
    have hm : MvPolynomial.monomial a r = r • MvPolynomial.monomial a (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, LinearMap.smul_apply, powerCoordinatePerp_monomial]
    apply (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ _).smul_mem
    change (powerMonomialPerp R a g).IsWeightedHomogeneous Nat.succ (e - d)
    simpa only [ha] using powerMonomialPerp_isWeightedHomogeneous R a hg

theorem powerCoordinatePerp_eq_zero_of_degree_lt (R : Type*) [CommRing R] [Algebra ℚ R]
    {f g : MvPolynomial ℕ R} {d e : ℕ} (hf : f.IsWeightedHomogeneous Nat.succ d)
    (hg : g.IsWeightedHomogeneous Nat.succ e) (he : e < d) : powerCoordinatePerp R f g = 0 := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add p q hp hq ihp ihq => rw [map_add, LinearMap.add_apply, ihp, ihq, add_zero]
  | monomial a r ha =>
    have hm : MvPolynomial.monomial a r = r • MvPolynomial.monomial a (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, LinearMap.smul_apply, powerCoordinatePerp_monomial,
      powerMonomialPerp_eq_zero_of_degree_lt R a hg (by rw [ha]; exact he), smul_zero]

theorem perp_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    {f g : SymmetricFunction R} {d e : ℕ} (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) :
    IsHomogeneous (perp R f g) (e - d) := by
  rw [perp_apply]
  exact powerSumAlgEquiv_isHomogeneous R (powerCoordinatePerp_isWeightedHomogeneous R
    (powerSumAlgEquiv_symm_isHomogeneous R hf) (powerSumAlgEquiv_symm_isHomogeneous R hg))

theorem perp_eq_zero_of_degree_lt (R : Type*) [CommRing R] [Algebra ℚ R]
    {f g : SymmetricFunction R} {d e : ℕ} (hf : IsHomogeneous f d) (hg : IsHomogeneous g e)
    (he : e < d) : perp R f g = 0 := by
  rw [perp_apply, powerCoordinatePerp_eq_zero_of_degree_lt R
    (powerSumAlgEquiv_symm_isHomogeneous R hf) (powerSumAlgEquiv_symm_isHomogeneous R hg) he, map_zero]

end LeanSF.SymmetricFunction
