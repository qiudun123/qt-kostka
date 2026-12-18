module

public import SymmetricFunctions.CompletePowerCoordinates

/-! The all-degree formula h_n = sum_{mu |- n} p_mu / z_mu, proved from Newton's recurrence. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem completeInPowerCoordinates_coeff (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (s : ℕ →₀ ℕ) :
    (completeInPowerCoordinates R n).coeff s =
      if Finsupp.weight Nat.succ s = n then algebraMap ℚ R (powerExponentZ s : ℚ)⁻¹ else 0 := by
  classical
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hs : Finsupp.weight Nat.succ s = n
    · rw [ite_eq_left hs]
      by_cases hn : n = 0
      · have hz : s = 0 := powerWeight_eq_zero s (hs.trans hn)
        subst s
        simp [hn]
      · have hnew := completeInPowerCoordinates_coeff_newton R n s
        have hterm : ∀ i ∈ Finset.range n,
            (if i ∈ s.support then
              (completeInPowerCoordinates R (n - (i + 1))).coeff (s - Finsupp.single i 1) else 0) =
            ((i + 1 : ℕ) : R) * (s i : R) * algebraMap ℚ R (powerExponentZ s : ℚ)⁻¹ := by
          intro i _
          by_cases hi : i ∈ s.support
          · have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have hw : Finsupp.weight Nat.succ (s - Finsupp.single i 1) = n - (i + 1) := by
              rw [powerWeight_sub_single s i hpos, hs]
            rw [ite_eq_left hi, ih (n - (i + 1)) (by omega), ite_eq_left hw]
            have hr := congrArg (algebraMap ℚ R) (inverse_powerExponentZ_sub_single s i hpos)
            simpa only [map_mul, map_natCast] using hr
          · have hz : s i = 0 := by
              by_contra hne
              exact hi (Finsupp.mem_support_iff.mpr hne)
            rw [ite_eq_right hi, hz, Nat.cast_zero, mul_zero, zero_mul]
        have hsum : (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : R) * (s i : R)) = (n : R) := by
          have hc := congrArg (Nat.cast : ℕ → R) (powerWeight_sum_range s n hs)
          simpa only [Nat.cast_sum, Nat.cast_mul] using hc
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum] at hnew
        have hunit : algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
          have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          have hc := congrArg (algebraMap ℚ R) (inv_mul_cancel₀ hq)
          simpa only [map_mul, map_natCast, map_one] using hc
        have hc := congrArg (fun r : R => algebraMap ℚ R (n : ℚ)⁻¹ * r) hnew
        simpa only [← mul_assoc, hunit, one_mul] using hc
    · rw [ite_eq_right hs]
      exact completeInPowerCoordinates_coeff_eq_zero R n s hs

theorem completeInPowerCoordinates_coeff_partition (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) :
    (completeInPowerCoordinates R n).coeff (partitionExponent μ) =
      algebraMap ℚ R (partitionZ μ : ℚ)⁻¹ := by
  rw [completeInPowerCoordinates_coeff, ite_eq_left (partitionExponent_weight μ), powerExponentZ_partition]

end LeanSF.SymmetricFunction
