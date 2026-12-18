module

public import Papers.QtKostka.Coordinates
public import Papers.QtKostka.ColorParity

/-!
# The two computations in the color test

Evaluate the row polynomial at the actual residue class of the variable.
Both evaluation and divisibility retain placement multiplicities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n : ℕ} {lam : Nat.Partition n} {ι : Type*}

/-- The shift multiplier is a unit at the root. -/
theorem tau_shift_ne_zero (n : ℕ) : 1 + tau n ^ colorBlock n ≠ 0 := by
  let _ : CharP (ColorField n) 2 := colorField_charP n
  rw [← CharTwo.sub_eq_add, sub_ne_zero]
  exact ((tau_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt (colorBlock_pos n).ne'
    (colorBlock_lt n)).symm

/-- The weight of all placements before making two hits per placement. -/
theorem mk_placement (s : Finset ι) (bs : ι → List (Color n)) :
    AdjoinRoot.mk (colorPolynomial n) (placementPolynomial s bs) = colorValue s bs := by
  simp only [placementPolynomial, colorValue, tau, map_sum, map_pow, AdjoinRoot.mk_X]

/-- The evaluation step in the forward implication, including wraparound. -/
theorem mk_rowPolynomial (s : Finset ι) (bs : ι → List (Color n)) :
    AdjoinRoot.mk (colorPolynomial n) (rowPolynomial s bs) =
      (1 + tau n ^ colorBlock n) * colorValue s bs := by
  have hd := AdjoinRoot.mk_eq_mk.mp (rowPolynomial_cyclic s bs)
  rw [← color_factorization] at hd
  have h := AdjoinRoot.mk_eq_mk.mpr (dvd_trans (dvd_mul_left _ _) hd)
  rw [map_mul, map_add, map_one, map_pow, AdjoinRoot.mk_X, mk_placement] at h
  exact h

/-- The two equal values in the equation preceding cancellation. -/
theorem tau_shift_identity (s : Finset ι) (bs : ι → List (Color n)) (e : ZMod 2)
    (h : rowPolynomial s bs = C e * (1 + X ^ colorBlock n)) :
    AdjoinRoot.of (colorPolynomial n) e * (1 + tau n ^ colorBlock n) =
      (1 + tau n ^ colorBlock n) * colorValue s bs := by
  rw [← mk_rowPolynomial, h, map_mul, map_add, map_one, map_pow, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C]
  rfl

/-- The polynomial divisibility used in the converse. -/
theorem placement_dvd_iff (s : Finset ι) (bs : ι → List (Color n)) (e : ZMod 2) :
    colorPolynomial n ∣ placementPolynomial s bs - C e ↔
      colorValue s bs = AdjoinRoot.of (colorPolynomial n) e := by
  rw [← mk_placement, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk]


end LeanSF.QtKostka
