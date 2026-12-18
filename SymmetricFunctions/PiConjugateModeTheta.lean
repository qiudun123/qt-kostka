module

public import SymmetricFunctions.ThetaMixedD0Recurrence
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual Pi-conjugate modes against every elementary Theta coefficient.
The positive input degree is retained throughout the conjugation. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem macdonaldD_mul_divideM_elementary_succ (r : ℤ) (k : ℕ) (f : Symmetric) :
    macdonaldD r (divideM (elementary RationalFunction (k + 1)) * f) -
      divideM (elementary RationalFunction (k + 1)) * macdonaldD r f =
      divideM (elementary RationalFunction k) * macdonaldD (r + 1) f := by
  rw [macdonaldD_mul, addM_divideM_elementary_succ, map_add,
    polynomialCoefficientContract_C]
  have hx : polynomialCoefficientContract RationalFunction Symmetric
      (fun s => macdonaldD (r + s) f)
      (Polynomial.X * Polynomial.C (divideM (elementary RationalFunction k))) =
      macdonaldD (r + 1) f * divideM (elementary RationalFunction k) := by
    rw [mul_comm Polynomial.X, ← pow_one (Polynomial.X : Polynomial Symmetric),
      polynomialCoefficientContract_mul_X_pow, polynomialCoefficientContract_C]
    simp only [Nat.cast_one, zero_add]
  rw [hx]
  simp only [Nat.cast_zero, add_zero]
  ring

theorem piConjugateD_isHomogeneous (r : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (piConjugateD r f) (n + r) := by
  dsimp only [piConjugateD, LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply macdonaldPi_isHomogeneous
  simpa only [← Nat.cast_add, Int.toNat_natCast] using
    macdonaldD_isHomogeneous (r : ℤ) (macdonaldPi_symm_isHomogeneous hf)

theorem piConjugateD_zero (f : Symmetric) : piConjugateD 0 f = D0 f := by
  change macdonaldPi (D0 (macdonaldPi.symm f)) = D0 f
  rw [← D0_macdonaldPi, LinearEquiv.apply_symm_apply]

theorem piConjugateD_thetaElementary_succ_commutator (r k : ℕ)
    {f : Symmetric} {n : ℕ} (hf : IsHomogeneous f n) (hn : 0 < n) :
    piConjugateD r (thetaElementary (k + 1) f) -
      thetaElementary (k + 1) (piConjugateD r f) =
      thetaElementary k (piConjugateD (r + 1) f) := by
  have hG := piConjugateD_isHomogeneous r hf
  have hGs := piConjugateD_isHomogeneous (r + 1) hf
  simp only [thetaElementary]
  rw [theta_of_isHomogeneous_pos _ hf hn,
    theta_of_isHomogeneous_pos _ hG (by omega),
    theta_of_isHomogeneous_pos _ hGs (by omega)]
  simp only [piConjugateD, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ← map_sub]
  apply congrArg macdonaldPi
  simpa only [Nat.cast_add, Nat.cast_one] using
    macdonaldD_mul_divideM_elementary_succ (r : ℤ) k (macdonaldPi.symm f)

theorem piConjugateD_thetaElementary_one_commutator (r : ℕ)
    {f : Symmetric} {n : ℕ} (hf : IsHomogeneous f n) (hn : 0 < n) :
    piConjugateD r (thetaElementary 1 f) - thetaElementary 1 (piConjugateD r f) =
      piConjugateD (r + 1) f := by
  simpa only [thetaElementary_zero, Module.End.one_apply] using
    piConjugateD_thetaElementary_succ_commutator r 0 hf hn

end LeanSF.CoefficientField
