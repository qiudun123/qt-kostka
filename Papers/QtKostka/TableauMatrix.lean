module

public import Papers.QtKostka.TableauConnection

/-!
# Matrix units for a fixed shape

A matrix unit sends the y-coordinate to the x-coordinate and
annihilates every other output row, including every other shape.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {x y z : SYT lam} {p : TypeAHecke.Hecke n (tau n)}

/-- A specified action, imposed simultaneously in every tableau representation. -/
def IsTableauUnit (x y : SYT lam) (p : Hecke n (tau n)) : Prop :=
  (∀ f, tableauAction lam p f x = f y) ∧
  (∀ w, w ≠ x → ∀ f, tableauAction lam p f w = 0) ∧
  (∀ μ : Nat.Partition n, μ ≠ lam → tableauAction μ p = 0)

/-- The projectors obtained by interpolation give the diagonal units. -/
theorem projector_isTableauUnit (x : SYT lam) : IsTableauUnit x x (tableauProjector x) :=
  ⟨tableauProjector_self x,fun _ h => tableauProjector_other h,
    fun _ h => tableauProjector_off x h⟩

/-- For a permitted switch the output and input coordinates are genuinely different. -/
theorem tableau_switch_ne {i : Fin (n-1)} (hi : adjacentWord i x.val = z.val) : x ≠ z := by
  rintro rfl
  exact switchLetters_ne (smallLetter_lt i).ne _ hi

/-- A permitted move of standard tableaux has a nonzero off-diagonal coefficient. -/
theorem tableau_moveWeight_ne {i : Fin (n-1)} (hi : adjacentWord i x.val = z.val) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    moveWeight (tau n) (tableauValue lam x.val (smallLetter i))
      (tableauValue lam x.val (largeLetter i)) ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hs : TableauStandard lam (adjacentWord i x.val) := hi.symm ▸ z.property
  dsimp only
  rw [moveWeight_eq (tau n) (x.property.adjacent_ne i)]
  exact div_ne_zero (sub_ne_zero.mpr (x.property.movable hs))
    (sub_ne_zero.mpr (x.property.adjacent_ne i).symm)

/-- Moving a unit with row z across an edge to row x, before normalizing the new row. -/
theorem IsTableauUnit.step_value (h : IsTableauUnit z y p) {i : Fin (n-1)}
    (hi : adjacentWord i x.val = z.val) (f : TableauSpace lam) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    tableauAction lam (generator n (tau n) i * p) f x =
      moveWeight (tau n) (tableauValue lam x.val (smallLetter i))
        (tableauValue lam x.val (largeLetter i)) * f y := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [map_mul, Module.End.mul_apply, tableauAction_generator, tableauOperator_apply, hi,
    extendTableau_on, h.1, h.2.1 x (tableau_switch_ne hi), exchange, mul_zero, zero_add]

end LeanSF.QtKostka
