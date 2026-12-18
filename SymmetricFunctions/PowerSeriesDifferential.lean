module

public import SymmetricFunctions.PowerSeriesEuler

/-! Uniqueness for formal Euler differential equations over commutative Q-algebras. -/

@[expose] public section

namespace LeanSF.PowerSeriesEuler

theorem eq_of_euler_eq_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    (S : PowerSeries A) (hS : PowerSeries.coeff 0 S = 0)
    {F G : PowerSeries A} (hF : euler F = F * S) (hG : euler G = G * S)
    (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G) : F = G := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact h0
    · have hFn := congrArg (PowerSeries.coeff n) hF
      have hGn := congrArg (PowerSeries.coeff n) hG
      simp only [coeff_euler, PowerSeries.coeff_mul] at hFn hGn
      have hs : (∑ a ∈ Finset.antidiagonal n, PowerSeries.coeff a.1 F * PowerSeries.coeff a.2 S) =
          ∑ a ∈ Finset.antidiagonal n, PowerSeries.coeff a.1 G * PowerSeries.coeff a.2 S := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases ha0 : a.2 = 0
        · rw [ha0, hS, mul_zero, mul_zero]
        · rw [ih a.1 (by have hsum := Finset.mem_antidiagonal.mp ha; omega)]
      have heq : (n : A) * PowerSeries.coeff n F = (n : A) * PowerSeries.coeff n G :=
        hFn.trans (hs.trans hGn.symm)
      have hunit : algebraMap ℚ A (n : ℚ)⁻¹ * (n : A) = 1 := by
        have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hc := congrArg (algebraMap ℚ A) (inv_mul_cancel₀ hq)
        simpa only [map_mul, map_natCast, map_one] using hc
      have hc := congrArg (fun a : A => algebraMap ℚ A (n : ℚ)⁻¹ * a) heq
      simpa only [← mul_assoc, hunit, one_mul] using hc

end LeanSF.PowerSeriesEuler
