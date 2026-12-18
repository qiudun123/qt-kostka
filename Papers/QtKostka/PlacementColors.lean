module

public import Papers.QtKostka.Placements
public import Papers.QtKostka.ColorParity

/-!
# Placement colors and the values of colored monomials

The assignment is indexed by reading positions. The original formula
sums over cells. All color calculations use representatives of the same
cycle, including the increment from the final color back to zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Choose the standard representative of a nonnegative integer. -/
def colorOf (n a : ℕ) : Color n :=
  ⟨a % colorModulus n, Nat.mod_lt _ ((colorBlock_pos n).trans (colorBlock_lt n))⟩

/-- The initial color used in the oddness test. -/
def zeroColor (n : ℕ) : Color n :=
  ⟨0, (colorBlock_pos n).trans (colorBlock_lt n)⟩

/-- Increment of color in the exchange procedure. -/
def nextColor (z : Color n) : Color n := colorOf n (z.val + 1)

/-- The power of the field generator assigned to the color. -/
noncomputable def colorPower (z : Color n) : ColorField n := tau n ^ z.val

/-- Whole color periods have no effect on the power. -/
theorem colorPower_colorOf (n a : ℕ) : colorPower (colorOf n a) = tau n ^ a :=
  pow_mod_color (tau n) (tau_isPrimitiveRoot n).pow_eq_one a

/-- Increment cyclically, including a possible wraparound. -/
theorem colorPower_next (z : Color n) : colorPower (nextColor z) = colorPower z * tau n := by
  rw [nextColor, colorPower_colorOf, pow_succ, colorPower]

/-- The residue b of a placement on the boxes of μ. -/
noncomputable def placementColor (μ : Nat.Partition n) (z : Color n)
    (p : Fin n → ℕ) : Color n :=
  colorOf n (z.val + ∑ i, boxLabel (reading μ i) * p i)

/-- Equivalence with the displayed sum over boxes, including the empty diagram. -/
theorem placementColor_cells (μ : Nat.Partition n) (z : Color n) (p : Fin n → ℕ) :
    placementColor μ z p =
      colorOf n (z.val + ∑ u : Cell μ, boxLabel u * p ((reading μ).symm u)) := by
  rw [placementColor, ← Equiv.sum_comp (reading μ)]
  simp only [Equiv.symm_apply_apply]

/-- All placement residues with repeats retained, even for equal colors. -/
noncomputable def placementResidues (μ : Nat.Partition n) (w : ContentWords n α)
    (e : Fin n → ℕ) (z : Color n) : List (Color n) :=
  (placements w e).toList.map (placementColor μ z)

/-- The sum of powers associated with a list of placement residues. -/
noncomputable def residueValue (bs : List (Color n)) : ColorField n :=
  (bs.map colorPower).sum

/-- Lists are summed by positions, with no quotient by the set of values. -/
theorem residueValue_get (bs : List (Color n)) :
    residueValue bs = ∑ j : Fin bs.length, tau n ^ (bs.get j).val := by
  have h := List.map_ofFn (g := colorPower (n := n)) (f := bs.get)
  rw [List.ofFn_get] at h
  rw [residueValue, h, List.sum_ofFn]
  rfl

/-- Sum over a set of columns, with the values of the lists calculated separately. -/
theorem colorValue_eq_sum {ι : Type*} (s : Finset ι) (bs : ι → List (Color n)) :
    colorValue s bs = ∑ i ∈ s, residueValue (bs i) := by
  simp only [colorValue, residueValue_get]

/-- Each distinct assignment contributes once, regardless of other assignments of its color. -/
theorem residueValue_placements (μ : Nat.Partition n) (w : ContentWords n α)
    (e : Fin n → ℕ) (z : Color n) :
    residueValue (placementResidues μ w e z) =
      ∑ p ∈ placements w e, colorPower (placementColor μ z p) := by
  rw [placementResidues, residueValue, List.map_map, Finset.sum_map_toList]
  rfl

/-- A colored monomial evaluated on the orbit, for an arbitrary nonnegative exponent. -/
noncomputable def coloredMonomial (μ : Nat.Partition n) (e : Fin n → ℕ)
    (z : Color n) (T : StandardWord n) : ColorField n :=
  colorPower z * ∏ j, coordinates μ T j ^ e j

/-- A placement obtained from a refinement T gives the corresponding colored monomial. -/
theorem placementColor_power (μ : Nat.Partition n) (e : Fin n → ℕ) (z : Color n)
    (T : StandardWord n) :
    colorPower (placementColor μ z (e ∘ T)) = coloredMonomial μ e z T := by
  rw [placementColor, colorPower_colorOf, pow_add, ← Finset.prod_pow_eq_pow_sum, coloredMonomial]
  apply congrArg (fun u => colorPower z * u)
  apply Fintype.prod_equiv T
  intro i
  rw [coordinates_apply, T.symm_apply_apply, pow_mul]
  rfl

end LeanSF.QtKostka
