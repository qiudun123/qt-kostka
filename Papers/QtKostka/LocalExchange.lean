module

public import Papers.QtKostka.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Local coefficients of the two filling operators

The two actions reverse the order of the input pair. The three-point
identity below remains valid when a moving coefficient is zero, which
is essential for the descent fibers.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {K : Type*} [Field K]

/-- The coefficient of the current point, with the ordered pair (x,y). -/
noncomputable def stay (t x y : K) : K := (t - 1) * y / (y - x)

/-- The coefficient of the point with the two entries interchanged. -/
noncomputable def moveWeight (t x y : K) : K := t - stay t x y

/-- The value at a point in terms of the function on that point and its neighbor. -/
noncomputable def exchange (t x y a b : K) : K :=
  stay t x y * a + moveWeight t x y * b

/-- The two diagonal coefficients have constant sum. -/
theorem stay_reverse (t : K) {x y : K} (h : x ≠ y) :
    stay t y x = t - 1 - stay t x y := by
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr h.symm
  unfold stay
  field_simp
  ring

/-- The explicit switched coefficient of the manuscript. -/
theorem moveWeight_eq (t : K) {x y : K} (h : x ≠ y) :
    moveWeight t x y = (y - t * x) / (y - x) := by
  have h₁ := sub_ne_zero.mpr h.symm
  unfold moveWeight stay
  field_simp
  ring

/-- The two terms over the common denominator. -/
theorem exchange_eq (t : K) {x y : K} (h : x ≠ y) (a b : K) :
    exchange t x y a b = ((t - 1) * y * a + (y - t * x) * b) / (y - x) := by
  rw [exchange, moveWeight_eq t h, stay, div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]

/-- A vertical adjacency in the diagram kills the moving term. -/
theorem exchange_vertical {t x y : K} (h : x ≠ y) (hy : y = t * x) (a b : K) :
    exchange t x y a b = t * a := by
  have hz : moveWeight t x y = 0 := by rw [moveWeight_eq t h, hy, sub_self, zero_div]
  rw [exchange, hz, zero_mul, add_zero, ← sub_eq_zero.mp hz]

/-- The numerical quadratic relation uses only separation of the two points. -/
theorem exchange_twice (t : K) {x y : K} (h : x ≠ y) (a b : K) :
    exchange t x y (exchange t x y a b) (exchange t y x b a) =
      (t - 1) * exchange t x y a b + t * a := by
  simp only [exchange, moveWeight, stay_reverse t h]
  ring

/-- The identity of three diagonal coefficients that controls the braid. -/
theorem stay_three (t : K) {x y z : K} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    stay t x y * stay t y z +
      stay t x z * (t - 1 - stay t x y - stay t y z) = 0 := by
  have h₁ := sub_ne_zero.mpr hxy.symm
  have h₂ := sub_ne_zero.mpr hyz.symm
  have h₃ := sub_ne_zero.mpr hxz.symm
  unfold stay
  field_simp
  ring

/-- The six function values in the two reduced products agree with their
actual coefficients, even at points where a switched coefficient vanishes. -/
theorem exchange_three (t : K) {x y z : K} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (a b c d e f : K) :
    exchange t x y
      (exchange t y z (exchange t x y a b) (exchange t x z c d))
      (exchange t x z (exchange t y x b a) (exchange t y z e f)) =
    exchange t y z
      (exchange t x y (exchange t y z a c) (exchange t x z b e))
      (exchange t x z (exchange t z y c a) (exchange t x y d f)) := by
  simp only [exchange, moveWeight, stay_reverse t hxy, stay_reverse t hyz]
  linear_combination ((stay t x y - stay t y z) * a +
    (t - stay t x y) * b - (t - stay t y z) * c) * stay_three t hxy hyz hxz

/-- The scalar identity for disjoint pairs. -/
theorem exchange_four (t x y z w a b c d : K) :
    exchange t x y (exchange t z w a c) (exchange t z w b d) =
      exchange t z w (exchange t x y a b) (exchange t x y c d) := by
  unfold exchange
  ring

end LeanSF.QtKostka
