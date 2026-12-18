module

public import Papers.QtKostka.TableauMatrix

/-!
# Moving a matrix unit between arbitrary output rows

Rescale the single nonzero moving coefficient and project onto the
new coordinate. Propagation along standard exchanges realizes all
matrix units independently across the different shapes.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {x y z : SYT lam} {p : TypeAHecke.Hecke n (tau n)}

/-- A single standard exchange transports a unit to the neighboring output coordinate. -/
theorem IsTableauUnit.step (h : IsTableauUnit z y p) {i : Fin (n-1)}
    (hi : adjacentWord i x.val = z.val) : ∃ q, IsTableauUnit x y q := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let c := moveWeight (tau n) (tableauValue lam x.val (smallLetter i))
    (tableauValue lam x.val (largeLetter i))
  have hn : c ≠ 0 := tableau_moveWeight_ne hi
  refine ⟨tableauProjector x * (c⁻¹ • (generator n (tau n) i * p)), ?_, ?_, ?_⟩
  · intro f
    rw [map_mul, Module.End.mul_apply, tableauProjector_self, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, h.step_value hi]
    exact inv_mul_cancel_left₀ hn _
  · intro w hw f
    rw [map_mul, Module.End.mul_apply, tableauProjector_other hw]
  · intro μ hm
    rw [map_mul, tableauProjector_off x hm, zero_mul]

/-- Existence of a simultaneous matrix unit for every pair of tableaux of the same shape. -/
theorem tableau_unit_exists (x y : SYT lam) : ∃ p, IsTableauUnit x y p := by
  apply tableau_path_induction y (P := fun z => ∃ p, IsTableauUnit z y p) _ _ x
  · exact ⟨_,projector_isTableauUnit y⟩
  · rintro a b i hi ⟨p,hp⟩
    exact hp.step hi

/-- An algebra element with the specified matrix unit in one block and zero elsewhere. -/
noncomputable def tableauUnit (x y : SYT lam) : Hecke n (tau n) :=
  (tableau_unit_exists x y).choose

/-- Its action in the selected block has exactly one nonzero matrix entry. -/
theorem tableauUnit_apply (x y : SYT lam) (f : TableauSpace lam) (w : SYT lam) :
    tableauAction lam (tableauUnit x y) f w = if w = x then f y else 0 := by
  by_cases hw : w = x
  · rw [ite_eq_left hw, hw]
    exact (tableau_unit_exists x y).choose_spec.1 f
  rw [ite_eq_right hw]
  exact (tableau_unit_exists x y).choose_spec.2.1 w hw f

/-- It vanishes identically in all other blocks. -/
theorem tableauUnit_off {μ : Nat.Partition n} (x y : SYT lam) (h : μ ≠ lam) :
    tableauAction μ (tableauUnit x y) = 0 :=
  (tableau_unit_exists x y).choose_spec.2.2 μ h

end LeanSF.QtKostka
