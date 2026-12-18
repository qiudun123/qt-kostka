module

public import Papers.QtKostka.KostkaCoefficients
public import SymmetricFunctions.Core.Macdonald

/-!
# The sum of the squares of the standard tableau numbers

Compute the Hall norm of the power of the first power sum directly
in the power coordinates, then expand the first argument in the
Schur basis. No decomposition of the Hecke algebra is used.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Singletons give the power monomial with exponent n at the first power sum. -/
theorem complete_one_power (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    complete R 1 ^ n = powerMonomialBasis R (Finsupp.single 0 n) := by
  rw [powerMonomialBasis_apply, ← MvPolynomial.X_pow_eq_monomial, map_pow,
    powerSumAlgEquiv_X, complete_one, ← powerSum_one]
  rfl

/-- The squared norm of the singleton power monomial is n factorial. -/
theorem complete_one_norm (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    hallForm R (complete R 1 ^ n) (complete R 1 ^ n) = (n.factorial : R) := by
  rw [complete_one_power, hallForm_powerMonomialBasis, ite_eq_left rfl, powerExponentZ,
    Finsupp.prod_single_index (by simp), zero_add, one_pow, one_mul]

/-- Pairing the singleton power with one Schur function counts standard tableaux. -/
theorem hallForm_singletons (R : Type*) [CommRing R] [Algebra ℚ R] (lam : Nat.Partition n) :
    hallForm R (schur R lam) (complete R 1 ^ n) = (Fintype.card (SYT lam) : R) := by
  have he := hallForm_kostkaCount R lam (onesContent_total n)
  rw [kostkaCount_ones] at he
  simpa only [onesContent, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using he

/-- The sum of squared counts over all shapes, also valid in degree zero. -/
theorem sum_sq_tableau (n : ℕ) :
    ∑ lam : Nat.Partition n, Fintype.card (SYT lam) ^ 2 = n.factorial := by
  have he := complete_one_norm ℚ n
  conv_lhs at he => lhs; rw [complete_one_schur]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hallForm_singletons, ← sq] at he
  exact_mod_cast he

end LeanSF.QtKostka
