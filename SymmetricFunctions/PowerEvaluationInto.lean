module

public import SymmetricFunctions.PowerRingHom

/-! Universal power-sum evaluation into any commutative algebra, including auxiliary alphabets. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def powerEvaluationInto (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommSemiring A] [Algebra R A] (p : ℕ+ → A) : SymmetricFunction R →ₐ[R] A :=
  (MvPolynomial.aeval p).comp (positivePowerSumAlgEquiv R).symm.toAlgHom

@[simp] theorem powerEvaluationInto_powerSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommSemiring A] [Algebra R A] (p : ℕ+ → A) (n : ℕ+) :
    powerEvaluationInto R A p (powerSum R n) = p n := by
  change MvPolynomial.aeval p ((positivePowerSumAlgEquiv R).symm (powerSum R n)) = _
  rw [positivePowerSumAlgEquiv_symm_powerSum, MvPolynomial.aeval_X]

theorem powerEvaluationInto_unique (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommSemiring A] [Algebra R A] (p : ℕ+ → A) (f : SymmetricFunction R →ₐ[R] A)
    (hf : ∀ n : ℕ+, f (powerSum R n) = p n) : f = powerEvaluationInto R A p := by
  apply power_algHom_ext
  intro n
  rw [powerEvaluationInto_powerSum]
  exact hf n

theorem powerEvaluation_eq_into (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : ℕ+ → SymmetricFunction R) : powerEvaluation R p = powerEvaluationInto R (SymmetricFunction R) p := by
  apply powerEvaluationInto_unique
  exact powerEvaluation_powerSum R p

end LeanSF.SymmetricFunction
