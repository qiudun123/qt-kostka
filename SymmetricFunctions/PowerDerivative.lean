module

public import SymmetricFunctions.HallPerp
public import SymmetricFunctions.CompletePowerCoordinates
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Concrete power-coordinate derivatives and the classical p_k Hall multiplication adjoint. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem powerCoordinateHallForm_monomial_coeff (R : Type*) [CommSemiring R]
    (s : ℕ →₀ ℕ) (r : R) (g : MvPolynomial ℕ R) :
    powerCoordinateHallForm R (MvPolynomial.monomial s r) g = r * (powerExponentZ s : R) * g.coeff s := by
  have hm : MvPolynomial.monomial s r = r • MvPolynomial.monomial s (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, LinearMap.BilinForm.smul_left, powerCoordinateHallForm_monomial_left]
  ring

theorem powerCoordinateHallForm_X_mul (R : Type*) [CommSemiring R]
    (i : ℕ) (f g : MvPolynomial ℕ R) :
    powerCoordinateHallForm R (MvPolynomial.X i * f) g =
      powerCoordinateHallForm R f (((i + 1 : ℕ) : R) • MvPolynomial.pderiv i g) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      add_comm (Finsupp.single i 1) s, powerCoordinateHallForm_monomial_coeff,
      powerCoordinateHallForm_monomial_coeff, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_pderiv, powerExponentZ_add_single, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  | add f₁ f₂ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]

noncomputable def powerDeriv (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  (powerSumAlgEquiv R).toLinearEquiv.toLinearMap.comp ((MvPolynomial.pderiv i).toLinearMap.comp
    (powerSumAlgEquiv R).symm.toLinearEquiv.toLinearMap)

theorem powerDeriv_apply (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) (f : SymmetricFunction R) :
    powerDeriv R i f = powerSumAlgEquiv R (MvPolynomial.pderiv i ((powerSumAlgEquiv R).symm f)) := rfl

theorem powerDeriv_mul (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) (f g : SymmetricFunction R) :
    powerDeriv R i (f * g) = powerDeriv R i f * g + f * powerDeriv R i g := by
  simp only [powerDeriv_apply, map_mul, Derivation.leibniz, map_add, smul_eq_mul,
    AlgEquiv.apply_symm_apply]
  ring

theorem powerDeriv_commute (R : Type*) [CommRing R] [Algebra ℚ R] (i j : ℕ) :
    Function.Commute (powerDeriv R i) (powerDeriv R j) := by
  intro f
  simp only [powerDeriv_apply, AlgEquiv.symm_apply_apply]
  rw [MvPolynomial.pderiv_comm]

theorem powerDeriv_powerSumAux_succ (R : Type*) [CommRing R] [Algebra ℚ R] (i j : ℕ) :
    powerDeriv R i (powerSumAux R (j + 1)) = if i = j then 1 else 0 := by
  rw [powerDeriv_apply, powerSumAlgEquiv_symm_powerSumAux_succ]
  by_cases hij : i = j
  · subst j
    rw [MvPolynomial.pderiv_X_self, map_one, ite_eq_left rfl]
  · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero, ite_eq_right hij]

theorem perp_powerSumAux_succ (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) :
    perp R (powerSumAux R (i + 1)) = ((i + 1 : ℕ) : R) • powerDeriv R i := by
  apply perp_unique R
  intro h g
  rw [hallForm_apply, map_mul, powerSumAlgEquiv_symm_powerSumAux_succ,
    powerCoordinateHallForm_X_mul]
  simp only [LinearMap.smul_apply, hallForm_apply, map_smul,
    powerDeriv_apply, AlgEquiv.symm_apply_apply]

theorem perp_powerSum (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ+) :
    perp R (powerSum R k) = ((k : ℕ) : R) • powerDeriv R ((k : ℕ) - 1) := by
  have hk : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.property
  have h := perp_powerSumAux_succ R ((k : ℕ) - 1)
  simpa only [hk, powerSum] using h

theorem pderiv_powerWeightedHomogeneous {R : Type*} [CommSemiring R] (i : ℕ)
    {f : MvPolynomial ℕ R} {d : ℕ} (hf : f.IsWeightedHomogeneous Nat.succ d) :
    (MvPolynomial.pderiv i f).IsWeightedHomogeneous Nat.succ (d - (i + 1)) := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _
  | add p q hp hq ihp ihq => simpa only [map_add] using ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.pderiv_monomial]
    by_cases hi : s i = 0
    · rw [hi, Nat.cast_zero, mul_zero, map_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _
    · apply MvPolynomial.isWeightedHomogeneous_monomial
      rw [powerWeight_sub_single s i (Nat.pos_of_ne_zero hi), hs]

theorem powerDeriv_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ)
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    IsHomogeneous (powerDeriv R i f) (d - (i + 1)) := by
  exact powerSumAlgEquiv_isHomogeneous R
    (pderiv_powerWeightedHomogeneous i (powerSumAlgEquiv_symm_isHomogeneous R hf))

end LeanSF.SymmetricFunction
