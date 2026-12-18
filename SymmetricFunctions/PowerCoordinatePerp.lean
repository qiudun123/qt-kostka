module

public import SymmetricFunctions.HallNondegenerate

/-! Explicit finite adjoints of polynomial multiplication in independent power coordinates. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def powerMonomialPerp (R : Type*) [CommRing R] [Algebra ℚ R] (a : ℕ →₀ ℕ) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  (MvPolynomial.basisMonomials ℕ R).constr R (fun t => if a ≤ t then
    algebraMap ℚ R ((powerExponentZ t : ℚ) * (powerExponentZ (t - a) : ℚ)⁻¹) •
      MvPolynomial.monomial (t - a) 1 else 0)

theorem powerMonomialPerp_monomial (R : Type*) [CommRing R] [Algebra ℚ R]
    (a t : ℕ →₀ ℕ) :
    powerMonomialPerp R a (MvPolynomial.monomial t 1) = if a ≤ t then
      algebraMap ℚ R ((powerExponentZ t : ℚ) * (powerExponentZ (t - a) : ℚ)⁻¹) •
        MvPolynomial.monomial (t - a) 1 else 0 :=
  Basis.constr_basis _ R _ t

noncomputable def powerCoordinatePerp (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  (MvPolynomial.basisMonomials ℕ R).constr R (powerMonomialPerp R)

theorem powerCoordinatePerp_monomial (R : Type*) [CommRing R] [Algebra ℚ R] (a : ℕ →₀ ℕ) :
    powerCoordinatePerp R (MvPolynomial.monomial a 1) = powerMonomialPerp R a :=
  Basis.constr_basis _ R _ a

theorem powerMonomialPerp_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ →₀ ℕ) (f g : MvPolynomial ℕ R) :
    powerCoordinateHallForm R (MvPolynomial.monomial a 1 * f) g =
      powerCoordinateHallForm R f (powerMonomialPerp R a g) := by
  classical
  have heq : (powerCoordinateHallForm R).compl₁₂
      (LinearMap.mulLeft R (MvPolynomial.monomial a 1)) LinearMap.id =
      (powerCoordinateHallForm R).compl₂ (powerMonomialPerp R a) := by
    apply (MvPolynomial.basisMonomials ℕ R).ext
    intro s
    apply (MvPolynomial.basisMonomials ℕ R).ext
    intro t
    simp only [MvPolynomial.coe_basisMonomials, LinearMap.compl₁₂_apply,
      LinearMap.compl₂_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    change powerCoordinateHallForm R (MvPolynomial.monomial a 1 * MvPolynomial.monomial s 1)
      (MvPolynomial.monomial t 1) = powerCoordinateHallForm R (MvPolynomial.monomial s 1)
        (powerMonomialPerp R a (MvPolynomial.monomial t 1))
    rw [MvPolynomial.monomial_mul_monomial, one_mul, powerCoordinateHallForm_monomial,
      powerMonomialPerp_monomial]
    by_cases hat : a ≤ t
    · rw [ite_eq_left hat, map_smul, smul_eq_mul, powerCoordinateHallForm_monomial]
      by_cases hsum : a + s = t
      · have hsub : t - a = s := by rw [← hsum, add_tsub_cancel_left]
        rw [ite_eq_left hsum, hsub, ite_eq_left rfl, powerExponentZ_ratio_mul]
        exact congrArg (fun u => (powerExponentZ u : R)) hsum
      · have hne : s ≠ t - a := by
          intro hs
          apply hsum
          rw [hs, add_comm, tsub_add_cancel_of_le hat]
        rw [ite_eq_right hsum, ite_eq_right hne, mul_zero]
    · have hne : a + s ≠ t := by
        intro hs
        apply hat
        rw [← hs]
        exact le_self_add
      rw [ite_eq_right hat, ite_eq_right hne, map_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq f) g

theorem powerCoordinatePerp_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (f h g : MvPolynomial ℕ R) :
    powerCoordinateHallForm R (f * h) g = powerCoordinateHallForm R h (powerCoordinatePerp R f g) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    have hm : MvPolynomial.monomial a r = r • MvPolynomial.monomial a (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, smul_mul_assoc, LinearMap.BilinForm.smul_left, map_smul, LinearMap.smul_apply,
      map_smul, smul_eq_mul, powerCoordinatePerp_monomial, powerMonomialPerp_adjoint]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, LinearMap.add_apply, ih₁, ih₂]

end LeanSF.SymmetricFunction
