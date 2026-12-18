module

public import SymmetricFunctions.HallPerpIdentities

/-! The power-sum adjoint removes one part from a complete function, and the h_r adjoint recurrence. -/

@[expose] public section

namespace LeanSF

theorem inverse_powerExponentZ_add_single_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    (s : ℕ →₀ ℕ) (i : ℕ) :
    ((i + 1 : ℕ) : R) * algebraMap ℚ R (powerExponentZ (s + Finsupp.single i 1) : ℚ)⁻¹ *
      ((s i : R) + 1) = algebraMap ℚ R (powerExponentZ s : ℚ)⁻¹ := by
  have hp : 0 < (s + Finsupp.single i 1 : ℕ →₀ ℕ) i := by simp
  have h := inverse_powerExponentZ_sub_single (s + Finsupp.single i 1) i hp
  rw [add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same] at h
  have hr := congrArg (algebraMap ℚ R) h
  simp only [map_mul, map_natCast] at hr
  calc
    _ = ((i + 1 : ℕ) : R) * ((s i : R) + 1) *
        algebraMap ℚ R (powerExponentZ (s + Finsupp.single i 1) : ℚ)⁻¹ := by ring
    _ = _ := by simpa only [Nat.cast_add, Nat.cast_one] using hr.symm

namespace SymmetricFunction

theorem completeInPowerCoordinates_pderiv (R : Type*) [CommRing R] [Algebra ℚ R] (i n : ℕ) :
    ((i + 1 : ℕ) : R) • MvPolynomial.pderiv i (completeInPowerCoordinates R n) =
      if i + 1 ≤ n then completeInPowerCoordinates R (n - (i + 1)) else 0 := by
  classical
  by_cases hn : i + 1 ≤ n
  · rw [ite_eq_left hn]
    apply MvPolynomial.ext
    intro s
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_pderiv,
      completeInPowerCoordinates_coeff, completeInPowerCoordinates_coeff]
    have hw : Finsupp.weight Nat.succ (s + Finsupp.single i 1) =
        Finsupp.weight Nat.succ s + (i + 1) := by rw [map_add, Finsupp.weight_single, one_smul]
    rw [hw]
    by_cases hs : Finsupp.weight Nat.succ s = n - (i + 1)
    · have hs' : Finsupp.weight Nat.succ s + (i + 1) = n := by omega
      rw [ite_eq_left hs, ite_eq_left hs']
      simpa only [mul_assoc] using inverse_powerExponentZ_add_single_mul R s i
    · have hs' : Finsupp.weight Nat.succ s + (i + 1) ≠ n := by omega
      rw [ite_eq_right hs, ite_eq_right hs', zero_mul, mul_zero]
  · rw [ite_eq_right hn]
    apply MvPolynomial.eq_zero_iff.mpr
    intro s
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_pderiv,
      completeInPowerCoordinates_coeff]
    have hs : Finsupp.weight Nat.succ (s + Finsupp.single i 1) ≠ n := by
      rw [map_add, Finsupp.weight_single, one_smul]
      omega
    rw [ite_eq_right hs, zero_mul, mul_zero]

theorem perp_powerSumAux_complete (R : Type*) [CommRing R] [Algebra ℚ R] (i n : ℕ) :
    perp R (powerSumAux R (i + 1)) (complete R n) =
      if i + 1 ≤ n then complete R (n - (i + 1)) else 0 := by
  apply (powerSumAlgEquiv R).symm.injective
  rw [perp_powerSumAux_succ, LinearMap.smul_apply, map_smul, powerDeriv_apply,
    AlgEquiv.symm_apply_apply]
  by_cases hn : i + 1 ≤ n
  · rw [ite_eq_left hn]
    exact (completeInPowerCoordinates_pderiv R i n).trans (ite_eq_left hn)
  · rw [ite_eq_right hn, map_zero]
    exact (completeInPowerCoordinates_pderiv R i n).trans (ite_eq_right hn)

theorem perp_complete_mul_powerSumAux (R : Type*) [CommRing R] [Algebra ℚ R]
    (r i : ℕ) (g : SymmetricFunction R) :
    perp R (complete R r) (powerSumAux R (i + 1) * g) =
      powerSumAux R (i + 1) * perp R (complete R r) g +
        if i + 1 ≤ r then perp R (complete R (r - (i + 1))) g else 0 := by
  rw [perp_mul_powerSumAux, perp_powerSumAux_complete]
  by_cases hi : i + 1 ≤ r <;>
    simp only [hi, ite_true, ite_false, perp_zero, LinearMap.zero_apply]

end SymmetricFunction
end LeanSF
