module

public import SymmetricFunctions.VertexOperator

/-! Exact power-sum commutators for every integer vertex mode. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem vertexOperator_mul_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (j : ℕ+) (f : SymmetricFunction R) :
    vertexOperator R a k (f * powerSum R j) = vertexOperator R a k f * powerSum R j +
      (a j : R) • vertexOperator R a (k + j) f := by
  rw [vertexOperator_apply, map_mul, addScaledAlphabet_powerSum, mul_add, map_add,
    polynomialCoefficientContract_mul_C, mul_smul_comm, map_smul,
    polynomialCoefficientContract_mul_X_pow]
  have hc : (fun r : ℕ => signedElementaryInt R (k + ((r + (j : ℕ) : ℕ) : ℤ))) =
      (fun r : ℕ => signedElementaryInt R ((k + j) + r)) := by
    funext r
    congr 1
    simp only [Nat.cast_add]
    omega
  rw [hc]
  rfl

theorem vertexOperator_commutator_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (j : ℕ+) (f : SymmetricFunction R) :
    vertexOperator R a k (powerSum R j * f) - powerSum R j * vertexOperator R a k f =
      (a j : R) • vertexOperator R a (k + j) f := by
  rw [mul_comm (powerSum R j) f, vertexOperator_mul_powerSum,
    mul_comm (vertexOperator R a k f) (powerSum R j), add_sub_cancel_left]

end LeanSF.SymmetricFunction
