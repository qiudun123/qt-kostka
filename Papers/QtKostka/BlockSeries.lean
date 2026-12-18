module

public import Papers.QtKostka.BlockSequence
import Mathlib.Tactic.Ring

/-!
# The weighted single-block formula

The two terms of the rectangular recursion have distinct boundary
factors. They combine to the next factor of the numerator. This proves
the polynomial identity even in rings with zero divisors.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {R : Type*} [CommRing R]

/-- The finite product (z;z)ₘ, indexed so that the first factor is 1-z. -/
def qProduct (z : R) (m : ℕ) : R := ∏ j ∈ Finset.range m, (1 - z ^ (j+1))

/-- The empty product convention. -/
theorem qProduct_zero (z : R) : qProduct z 0 = 1 := by simp [qProduct]

/-- Appending the final factor to the product. -/
theorem qProduct_succ (z : R) (m : ℕ) :
    qProduct z (m+1) = qProduct z m * (1 - z ^ (m+1)) := Finset.prod_range_succ _ _

/-- The left side of (55), with both endpoints included. -/
noncomputable def blockSeries (z : R) (a b : ℕ) : R :=
  ∑ v : BlockSequence a b, z ^ blockWeight v

/-- The empty or zero-height rectangle has one contribution of weight zero. -/
theorem blockSeries_boundary (z : R) (a b : ℕ) (h : a = 0 ∨ b = 0) : blockSeries z a b = 1 := by
  let _ := uniqueSequence h
  rw [blockSeries, Fintype.sum_unique]
  change z ^ blockWeight (zeroSequence a b) = 1
  rw [blockWeight_zero, pow_zero]

/-- The two terms correspond to the two possible locations of the last digit. -/
theorem blockSeries_step (z : R) (a b : ℕ) :
    blockSeries z (a+1) (b+1) =
      blockSeries z (a+1) b + blockSeries z a (b+1) * z ^ (b+1) := by
  rw [blockSeries, ← Equiv.sum_comp (blockSplit a b) (fun v => z ^ blockWeight v),
    Fintype.sum_sum_type, blockSeries, blockSeries, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  change z ^ blockWeight (appendMaximum v) = _
  rw [blockWeight_appendMaximum, pow_add]

/-- Identity (55) after multiplication by its denominator. -/
theorem blockSeries_mul (z : R) (a b : ℕ) :
    blockSeries z a b * qProduct z a * qProduct z b = qProduct z (a+b) := by
  induction a generalizing b with
  | zero =>
    rw [blockSeries_boundary z _ _ (.inl rfl), qProduct_zero, Nat.zero_add, one_mul, one_mul]
  | succ a ha =>
    induction b with
    | zero =>
      rw [blockSeries_boundary z _ _ (.inr rfl), qProduct_zero, Nat.add_zero, one_mul, mul_one]
    | succ b hb =>
      rw [blockSeries_step]
      calc
        _ = blockSeries z (a+1) b * qProduct z (a+1) * qProduct z b * (1 - z^(b+1)) +
            blockSeries z a (b+1) * qProduct z a * qProduct z (b+1) *
              (z^(b+1) * (1 - z^(a+1))) := by
                rw [qProduct_succ z a, qProduct_succ z b]
                ring
        _ = qProduct z (a+1+b) * (1 - z^(a+1+(b+1))) := by
              rw [hb, ha, show a+(b+1) = a+1+b by omega, pow_add z (a+1) (b+1)]
              ring
        _ = _ := by rw [Nat.add_succ (a+1) b, qProduct_succ z (a+1+b)]

/-- The quotient identity at every specialization where the denominator is invertible. -/
theorem blockSeries_div {K : Type*} [Field K] (z : K) (a b : ℕ)
    (h : qProduct z a * qProduct z b ≠ 0) :
    blockSeries z a b = qProduct z (a+b) / (qProduct z a * qProduct z b) := by
  rw [eq_div_iff h, ← mul_assoc, blockSeries_mul]

end LeanSF.QtKostka
