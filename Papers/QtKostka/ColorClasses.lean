module

public import Papers.QtKostka.PlacementColors

/-!
# Colors as cyclic residues

The ordered representatives used in the rows and lists are in
bijection with the residue ring. Both color shifts and the placement
formula agree with addition there, including wraparound.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The block size is exactly one third of the modulus. -/
theorem colorBlock_div (n : ℕ) : colorBlock n = colorModulus n / 3 := by
  rw [colorModulus_eq]
  omega

/-- Send an ordered color to its residue class, with inverse given by val. -/
noncomputable def colorClass (n : ℕ) : Color n ≃ ZMod (colorModulus n) := by
  let _ : NeZero (colorModulus n) := ⟨(Nat.zero_lt_of_lt (twice_lt_colorModulus n)).ne'⟩
  exact {
    toFun := fun c => c.val
    invFun := fun c => ⟨c.val, ZMod.val_lt c⟩
    left_inv := fun c => Fin.ext ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt c.isLt))
    right_inv := ZMod.natCast_zmod_val }

/-- Representative order is the usual order on the least nonnegative residues. -/
theorem colorClass_val (c : Color n) : (colorClass n c).val = c.val :=
  (ZMod.val_natCast _ c.val).trans (Nat.mod_eq_of_lt c.isLt)

/-- Reduction before or after passing to the ring gives the same class. -/
theorem colorClass_of (n a : ℕ) : colorClass n (colorOf n a) = (a : ZMod (colorModulus n)) := by
  let _ : NeZero (colorModulus n) := ⟨(Nat.zero_lt_of_lt (twice_lt_colorModulus n)).ne'⟩
  apply ZMod.val_injective
  rw [colorClass_val, ZMod.val_natCast]
  rfl

/-- The extra hit in a row occurs at b+h. -/
theorem colorClass_shift (b : Color n) :
    colorClass n (shiftedColor b) = colorClass n b + (colorBlock n : ZMod (colorModulus n)) := by
  change colorClass n (colorOf n (b.val + colorBlock n)) = _
  rw [colorClass_of, Nat.cast_add]
  rfl

/-- Step 3 increments the class by one. -/
theorem colorClass_next (c : Color n) : colorClass n (nextColor c) = colorClass n c + 1 := by
  rw [nextColor, colorClass_of, Nat.cast_add, Nat.cast_one]
  rfl

/-- Equation (16) in the residue ring itself. -/
theorem colorClass_placement (μ : Nat.Partition n) (z : Color n) (p : Fin n → ℕ) :
    colorClass n (placementColor μ z p) = colorClass n z +
      ∑ u : Cell μ, (boxLabel u : ZMod (colorModulus n)) * p ((reading μ).symm u) := by
  rw [placementColor_cells, colorClass_of, Nat.cast_add, Nat.cast_sum]
  simp only [Nat.cast_mul]
  rfl

end LeanSF.QtKostka
