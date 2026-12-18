module

public import Papers.QtKostka.ColorBits

/-!
# Checked reduction of binary polynomials

Each step of reduction preserves the value by the defining trinomial
of the original color field. No independent field model is assumed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- The generator satisfies the color relation. -/
theorem tau_trinomial (n : ℕ) :
    1 + tau n ^ colorBlock n + tau n ^ (2 * colorBlock n) = 0 := by
  have h : AdjoinRoot.mk (colorPolynomial n) (colorPolynomial n) = 0 := AdjoinRoot.mk_self
  change 1 + AdjoinRoot.mk (colorPolynomial n) X ^ colorBlock n +
    AdjoinRoot.mk (colorPolynomial n) X ^ (2 * colorBlock n) = 0
  rw [← map_pow,← map_pow,← map_one (AdjoinRoot.mk (colorPolynomial n)),← map_add,← map_add]
  exact h

/-- Encode a multiple of the relation. The multiplier itself is given by its bits. -/
def bitMultiple (n a : ℕ) : ℕ :=
  a ^^^ (a <<< colorBlock n) ^^^ (a <<< (2 * colorBlock n))

/-- A certified multiple of the trinomial evaluates to zero. -/
theorem bitMultiple_zero (n a : ℕ) : bitValue n (bitMultiple n a) = 0 := by
  rw [bitMultiple,bitValue_xor,bitValue_xor,bitValue_shift,bitValue_shift]
  simpa only [mul_add,mul_one,mul_zero] using congrArg (bitValue n a * ·) (tau_trinomial n)

/-- One reduction step clears the whole leading block. -/
def bitStep (n a : ℕ) : ℕ :=
  a ^^^ bitMultiple n (a >>> (2 * colorBlock n))

/-- The step preserves the value without a hypothesis on bit length. -/
theorem bitStep_value (n a : ℕ) : bitValue n (bitStep n a) = bitValue n a := by
  rw [bitStep,bitValue_xor,bitMultiple_zero,add_zero]

/-- A fixed number of reductions. Only equalities of the result to zero or one are used. -/
def bitReduce (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | b+1, a => bitReduce n b (bitStep n a)

/-- Every successful certificate is an actual evaluation in the given field. -/
theorem bitReduce_value (n b a : ℕ) : bitValue n (bitReduce n b a) = bitValue n a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih => rw [bitReduce,ih,bitStep_value]

end LeanSF.QtKostka
