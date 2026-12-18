module

public import SymmetricFunctions.VertexOperator
public import SymmetricFunctions.PolynomialCoefficientProduct

/-! The actual product rule for all integer vertex modes and arbitrary symmetric functions. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem vertexOperator_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) (f g : SymmetricFunction R) :
    vertexOperator R a k (f * g) =
      polynomialCoefficientContract R (SymmetricFunction R)
        (fun r => vertexOperator R a (k + r) g) (addScaledAlphabet R a f) := by
  rw [vertexOperator_apply, map_mul, polynomialCoefficientContract_mul]
  have hc : (fun r : ℕ => polynomialCoefficientContract R (SymmetricFunction R)
      (fun j => signedElementaryInt R (k + ((j + r : ℕ) : ℤ))) (addScaledAlphabet R a g)) =
      (fun r : ℕ => vertexOperator R a (k + r) g) := by
    funext r
    rw [vertexOperator_apply]
    apply congrArg (fun c : ℕ → SymmetricFunction R =>
      polynomialCoefficientContract R (SymmetricFunction R) c (addScaledAlphabet R a g))
    funext j
    apply congrArg (signedElementaryInt R)
    simp only [Nat.cast_add]
    omega
  rw [hc]

theorem vertexOperator_mul_eq_sum_range (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℤ) {f : SymmetricFunction R} {n : ℕ} (hf : IsHomogeneous f n)
    (g : SymmetricFunction R) :
    vertexOperator R a k (f * g) = ∑ r ∈ Finset.range (n + 1),
      (addScaledAlphabet R a f).coeff r * vertexOperator R a (k + r) g := by
  rw [vertexOperator_mul, polynomialCoefficientContract_eq_sum_range R (SymmetricFunction R) _ _ n
    (fun r hr => coeff_addScaledAlphabet_eq_zero_of_degree_lt R a hf r hr)]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

end LeanSF.SymmetricFunction
