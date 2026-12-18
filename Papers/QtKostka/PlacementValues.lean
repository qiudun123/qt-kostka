module

public import Papers.QtKostka.PlacementColors

/-!
# The value of all placements on a flag row

The correspondence works for any fixed refinement. Relabeling a
refinement within a block only permutes the terms of the block monomial.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α} {T : StandardWord n}

/-- The type L value of a single column. -/
theorem placementValue_standard (μ : Nat.Partition n) (T : StandardWord n)
    (e : Fin n → ℕ) (z : Color n) :
    residueValue (placementResidues μ (standardOnesEquiv n T) e z) =
      coloredMonomial μ e z T := by
  rw [residueValue_placements, placements_standard, Finset.sum_singleton, placementColor_power]

/-- The actual evaluation of a block polynomial, indexed by its distinct terms. -/
theorem coloredBlock_sum (μ : Nat.Partition n) (e : Admissible n α) (z : Color n)
    (T : StandardWord n) :
    colorPower z * blockValue μ e T =
      ∑ u ∈ rearrangements e, coloredMonomial μ (artinPowers u) z T := by
  simp only [blockValue, blockMonomial, map_sum, map_prod, map_pow, MvPolynomial.eval_X,
    Finset.mul_sum, coloredMonomial, artinPowers]

/-- Flag values from placements coincide with block polynomial evaluations. -/
theorem placementValue_block (μ : Nat.Partition n) (h : IsRefinement α w.val T)
    (e : Admissible n α) (z : Color n) :
    residueValue (placementResidues μ w (artinPowers e.val) z) =
      colorPower z * blockValue μ e T := by
  rw [residueValue_placements, placements_eq_image h, Finset.sum_image
    (placement_digits_injective T).injOn, coloredBlock_sum]
  exact Finset.sum_congr rfl fun _ _ => placementColor_power _ _ _ _

/-- In the singleton case, the block formula is the ordinary colored monomial. -/
theorem coloredBlock_ones (μ : Nat.Partition n) (e : Admissible n (onesContent n))
    (z : Color n) (T : StandardWord n) :
    colorPower z * blockValue μ e T = coloredMonomial μ (artinPowers e.val) z T := by
  rw [coloredBlock_sum, rearrangements_ones, Finset.sum_singleton]

/-- With no repeated entries in a block, all refinements contribute different assignments. -/
theorem placementValue_distinct (μ : Nat.Partition n) (w : ContentWords n α)
    (e : Fin n → ℕ) (z : Color n) (he : BlockDistinct α e) :
    residueValue (placementResidues μ w e z) =
      ∑ S ∈ allRefinements w, coloredMonomial μ e z S := by
  rw [residueValue_placements, placements, Finset.sum_image (placement_refinement_injOn he w)]
  exact Finset.sum_congr rfl fun _ _ => placementColor_power _ _ _ _

end LeanSF.QtKostka
