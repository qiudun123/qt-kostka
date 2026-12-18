module

public import Papers.QtKostka.SquareCounterexample

/-!
# Binary coefficient lists in the color field

For the small-word certificates store a polynomial in the field
generator by its bits. Evaluation, exclusive or and shifting are
related by ordinary identities in characteristic two.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Interpret the binary digits as coefficients of successive powers of the actual root. -/
noncomputable def bitValue (n : ℕ) : ℕ → ColorField n
  | 0 => 0
  | a+1 => (if (a+1)%2 = 1 then 1 else 0) + tau n * bitValue n ((a+1)/2)
termination_by a => a
decreasing_by omega

/-- The constant zero polynomial. -/
theorem bitValue_zero (n : ℕ) : bitValue n 0 = 0 := by rw [bitValue]

/-- The recurrence including zero. -/
theorem bitValue_step (n a : ℕ) :
    bitValue n a = (if a%2 = 1 then 1 else 0) + tau n * bitValue n (a/2) := by
  cases a with
  | zero => simp [bitValue_zero]
  | succ a => rw [bitValue]

/-- The constant one polynomial. -/
theorem bitValue_one (n : ℕ) : bitValue n 1 = 1 := by
  rw [bitValue_step]
  simp [bitValue_zero]

/-- Addition of the two coefficients at one bit. -/
theorem parity_digit (n a b : ℕ) :
    (if (a ^^^ b)%2 = 1 then 1 else 0 : ColorField n) =
      (if a%2 = 1 then 1 else 0) + (if b%2 = 1 then 1 else 0) := by
  let _ : CharP (ColorField n) 2 := colorField_charP n
  rw [if_congr Nat.xor_mod_two_eq_one rfl rfl]
  by_cases ha : a%2 = 1 <;> by_cases hb : b%2 = 1 <;>
    simp [ha,hb,CharTwo.add_self_eq_zero]

/-- Exclusive or is addition for all lengths, without truncation. -/
theorem bitValue_xor (n a b : ℕ) : bitValue n (a ^^^ b) = bitValue n a + bitValue n b := by
  by_cases ha : a = 0
  · simp [ha,bitValue_zero]
  rw [bitValue_step n (a ^^^ b),bitValue_step n a,bitValue_step n b,
    Nat.xor_div_two,parity_digit,bitValue_xor n (a/2) (b/2),mul_add]
  abel
termination_by a
decreasing_by omega

/-- Shifting one bit multiplies by the field generator. -/
theorem bitValue_double (n a : ℕ) : bitValue n (a*2) = tau n * bitValue n a := by
  rw [bitValue_step]
  simp

/-- Exact multiplication by a power of the generator. -/
theorem bitValue_shift (n a b : ℕ) : bitValue n (a <<< b) = bitValue n a * tau n ^ b := by
  rw [Nat.shiftLeft_eq]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,← mul_assoc,bitValue_double,ih,pow_succ]
    ac_rfl

end LeanSF.QtKostka
