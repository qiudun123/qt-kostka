module

public import Papers.QtKostka.MatrixTransitions

/-!
# Independent realization of one block

Use the simultaneous matrix units to realize an arbitrary linear
operator on one tableau space, with all other blocks acting by zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The basis vector at one tableau, normalized to one at that coordinate. -/
noncomputable def tableauDelta (x : SYT lam) : TableauSpace lam :=
  fun y => if y = x then 1 else 0

/-- Tableau functions expand in their delta coordinates. -/
theorem tableauDelta_sum (f : TableauSpace lam) :
    ∑ x, f x • tableauDelta x = f := by
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [Pi.smul_apply, smul_eq_mul, tableauDelta, ite_eq_left rfl, mul_one]
  · intro z _ hz
    rw [Pi.smul_apply, tableauDelta, ite_eq_right hz.symm, smul_zero]

/-- Applying an operator to a vector in coordinates. -/
theorem tableauOperator_sum (A : Module.End (ColorField n) (TableauSpace lam))
    (f : TableauSpace lam) (w : SYT lam) :
    ∑ y, A (tableauDelta y) w * f y = A f w := by
  have he := congrArg (fun g => A g w) (tableauDelta_sum f)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  exact (Finset.sum_congr rfl fun y _ => mul_comm _ _).trans he

/-- A preimage of one operator supported at one shape, by its matrix entries. -/
noncomputable def tableauBlock (lam : Nat.Partition n)
    (A : Module.End (ColorField n) (TableauSpace lam)) : Hecke n (tau n) :=
  ∑ x : SYT lam, ∑ y : SYT lam, A (tableauDelta y) x • tableauUnit x y

/-- The selected block has the prescribed action. -/
theorem tableauBlock_self (lam : Nat.Partition n)
    (A : Module.End (ColorField n) (TableauSpace lam)) :
    tableauAction lam (tableauBlock lam A) = A := by
  apply LinearMap.ext
  intro f
  funext w
  simp only [tableauBlock, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tableauUnit_apply]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simp only
    exact tableauOperator_sum A f w
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right hx.symm, mul_zero]

/-- Every other shape has zero action. -/
theorem tableauBlock_off {μ : Nat.Partition n} (h : μ ≠ lam)
    (A : Module.End (ColorField n) (TableauSpace lam)) :
    tableauAction μ (tableauBlock lam A) = 0 := by
  simp only [tableauBlock, map_sum, map_smul, tableauUnit_off _ _ h, smul_zero, Finset.sum_const_zero]

end LeanSF.QtKostka
