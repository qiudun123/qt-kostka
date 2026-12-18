module

public import SymmetricFunctions.PowerDerivative
public import SymmetricFunctions.CompletePowerCoefficients

/-! Vacuum values and multiplication commutators for the concrete Hall adjoints. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem hallForm_right_one (R : Type*) [CommRing R] [Algebra ℚ R] (f : SymmetricFunction R) :
    hallForm R f 1 = ((powerSumAlgEquiv R).symm f).coeff 0 := by
  rw [hallForm_apply, map_one]
  have h := powerCoordinateHallForm_monomial_right R ((powerSumAlgEquiv R).symm f) 0
  simpa using h

theorem perp_apply_one (R : Type*) [CommRing R] [Algebra ℚ R] (f : SymmetricFunction R) :
    perp R f 1 = MvPolynomial.C (((powerSumAlgEquiv R).symm f).coeff 0) := by
  apply hallForm_right_ext R
  intro h
  rw [← perp_adjoint, hallForm_right_one, map_mul]
  have hm : (((powerSumAlgEquiv R).symm f) * ((powerSumAlgEquiv R).symm h)).coeff 0 =
      ((powerSumAlgEquiv R).symm f).coeff 0 * ((powerSumAlgEquiv R).symm h).coeff 0 :=
    map_mul MvPolynomial.constantCoeff _ _
  rw [hm]
  have hc : (MvPolynomial.C (((powerSumAlgEquiv R).symm f).coeff 0) : SymmetricFunction R) =
      (((powerSumAlgEquiv R).symm f).coeff 0) • (1 : SymmetricFunction R) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hc, map_smul, smul_eq_mul, hallForm_right_one]

theorem perp_complete_one (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    perp R (complete R n) 1 = if n = 0 then 1 else 0 := by
  rw [perp_apply_one]
  change MvPolynomial.C ((completeInPowerCoordinates R n).coeff 0) = _
  rw [completeInPowerCoordinates_coeff]
  by_cases hn : n = 0
  · subst n
    simp
  · have hne : 0 ≠ n := Ne.symm hn
    simp [hn, hne]

theorem perp_complete_C (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (r : R) :
    perp R (complete R n) (MvPolynomial.C r) = if n = 0 then MvPolynomial.C r else 0 := by
  have hr : (MvPolynomial.C r : SymmetricFunction R) = r • (1 : SymmetricFunction R) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hr, map_smul, perp_complete_one]
  by_cases hn : n = 0 <;> simp [hn]

theorem perp_adjoint_right (R : Type*) [CommRing R] [Algebra ℚ R] (f h g : SymmetricFunction R) :
    hallForm R h (f * g) = hallForm R (perp R f h) g := by
  calc
    _ = hallForm R (f * g) h := (hallForm_isSymm R).eq _ _
    _ = hallForm R g (perp R f h) := perp_adjoint R f g h
    _ = _ := (hallForm_isSymm R).eq _ _

theorem perp_powerSumAux_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    (i : ℕ) (f g : SymmetricFunction R) :
    perp R (powerSumAux R (i + 1)) (f * g) =
      perp R (powerSumAux R (i + 1)) f * g + f * perp R (powerSumAux R (i + 1)) g := by
  simp only [perp_powerSumAux_succ, LinearMap.smul_apply, powerDeriv_mul, smul_add,
    smul_mul_assoc, mul_smul_comm]

theorem perp_mul_powerSumAux (R : Type*) [CommRing R] [Algebra ℚ R]
    (i : ℕ) (f g : SymmetricFunction R) :
    perp R f (powerSumAux R (i + 1) * g) =
      powerSumAux R (i + 1) * perp R f g + perp R (perp R (powerSumAux R (i + 1)) f) g := by
  apply hallForm_right_ext R
  intro h
  calc
    _ = hallForm R (f * h) (powerSumAux R (i + 1) * g) := (perp_adjoint R f h _).symm
    _ = hallForm R (perp R (powerSumAux R (i + 1)) (f * h)) g := perp_adjoint_right R _ _ _
    _ = hallForm R (perp R (powerSumAux R (i + 1)) f * h) g +
        hallForm R (f * perp R (powerSumAux R (i + 1)) h) g := by
      rw [perp_powerSumAux_mul, map_add, LinearMap.add_apply]
    _ = hallForm R h (perp R (perp R (powerSumAux R (i + 1)) f) g) +
        hallForm R (perp R (powerSumAux R (i + 1)) h) (perp R f g) := by
      rw [perp_adjoint, perp_adjoint]
    _ = hallForm R h (perp R (perp R (powerSumAux R (i + 1)) f) g) +
        hallForm R h (powerSumAux R (i + 1) * perp R f g) := by rw [perp_adjoint_right]
    _ = _ := by rw [map_add]; exact add_comm _ _

end LeanSF.SymmetricFunction
