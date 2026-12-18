module

public import Papers.QtKostka.HigherFlags

/-!
# The interval of exponents in the opposite exchange

The two summation endpoints are fixed by the actual adjacent exponents.
A telescoping sum proves the divided difference, including equal entries
and either order of unequal entries.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {R : Type*} [CommRing R]

/-- Multiply by x-y to telescope on a half-open interval with fixed total exponent. -/
theorem exchangeInterval_telescope (x y : R) {a b N : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    (x-y) * (∑ j ∈ Finset.Ioc a b, x^j * y^(N-j)) =
      x * (x^b * y^(N-b) - x^a * y^(N-a)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have he : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [he, Finset.sum_insert (by simp), mul_add, ih (by omega)]
    rw [show N-b = N-(b+1)+1 by omega, pow_succ x b, pow_succ y (N-(b+1))]
    ring

/-- The exact range of powers in Equation (90). -/
def exchangeSum (x y : R) (a b : ℕ) : R :=
  ∑ j ∈ Finset.Ioc (min a b) (max a b), x^j * y^(a+b-j)

/-- In characteristic two the order of the adjacent exponents does not change the sign. -/
theorem exchangeSum_mul [CharP R 2] (x y : R) (a b : ℕ) :
    (x-y) * exchangeSum x y a b = x * (x^a * y^b - x^b * y^a) := by
  rw [exchangeSum, exchangeInterval_telescope x y (min_le_max) (by omega)]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.add_sub_cancel, Nat.add_sub_cancel_left,
      ← neg_sub (x^a * y^b), CharTwo.neg_eq]
  · rw [min_eq_right h, max_eq_left h, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

/-- The zero-length interval adds nothing. -/
theorem exchangeSum_self (x y : R) (a : ℕ) : exchangeSum x y a a = 0 := by
  simp [exchangeSum]

variable {K : Type*} [Field K] [CharP K 2]

/-- The full divided-difference term with its two color coefficients. -/
theorem exchangeSum_div (t z : K) {x y : K} (h : x ≠ y) (a b : ℕ) :
    z * (t-1) * x * ((x^a*y^b - x^b*y^a) / (x-y)) =
      (z + z*t) * exchangeSum x y a b := by
  rw [← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr h), mul_assoc (z + z*t),
    mul_comm (exchangeSum x y a b), exchangeSum_mul, sub_eq_add_neg t, CharTwo.neg_eq]
  ring

omit [CharP K 2] in
/-- The first equality in (90) before expanding the interval. -/
theorem exchange_divided (t z : K) (x y : K) (a b : ℕ) :
    exchange t y x (z * (x^a*y^b)) (z * (x^b*y^a)) - z*t * (x^b*y^a) =
      z * (t-1) * x * ((x^a*y^b - x^b*y^a) / (x-y)) := by
  rw [exchange, moveWeight, stay]
  ring

/-- The exchange is the transposed term plus exactly the two colors for each integer. -/
theorem exchange_powers (t z : K) {x y : K} (h : x ≠ y) (a b : ℕ) :
    exchange t y x (z * (x^a*y^b)) (z * (x^b*y^a)) =
      z*t * (x^b*y^a) + (z + z*t) * exchangeSum x y a b := by
  rw [← exchangeSum_div t z h, ← exchange_divided]
  ring

end LeanSF.QtKostka
