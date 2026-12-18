module

public import Papers.QtKostka.TableauUnitLaws

/-!
# Decomposing the identity of the algebra

Each diagonal sum is the identity on the chosen block and zero
elsewhere. Their sum gives a resolution of the identity in every
module of the algebra.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- The central idempotent of one tableau block. -/
noncomputable def shapeProjection (lam : Nat.Partition n) : Hecke n (tau n) :=
  ∑ x : SYT lam, tableauUnit x x

/-- On its own shape this sum acts by the identity map. -/
theorem shapeProjection_self (lam : Nat.Partition n) :
    tableauAction lam (shapeProjection lam) = 1 := by
  apply LinearMap.ext
  intro f
  rw [shapeProjection, map_sum, LinearMap.sum_apply, Module.End.one_apply]
  simp only [tableauUnit_vector, tableauDelta_sum]

/-- The projection of another shape acts by zero. -/
theorem shapeProjection_off (h : μ ≠ lam) :
    tableauAction μ (shapeProjection lam) = 0 := by
  simp only [shapeProjection, map_sum, tableauUnit_off _ _ h, Finset.sum_const_zero]

/-- The projections sum to the identity in the algebra itself. -/
theorem shapeProjection_sum (n : ℕ) : ∑ lam : Nat.Partition n, shapeProjection lam = 1 := by
  apply eq_of_tableauAction
  intro μ
  rw [map_sum, map_one, Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
  · exact shapeProjection_self μ
  · exact fun _ _ h => shapeProjection_off h.symm

/-- Resolution of every vector by all diagonal coordinates. -/
theorem tableauUnit_sum (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (v : V) :
    ∑ μ : Nat.Partition n, ∑ x : SYT μ, ρ (tableauUnit x x) v = v := by
  have he := DFunLike.congr_fun (congrArg ρ (shapeProjection_sum n)) v
  simpa only [shapeProjection, map_sum, LinearMap.sum_apply, map_one, Module.End.one_apply] using he

/-- The sum of diagonal units in a single block commutes with all elements. -/
theorem shapeProjection_comm (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    shapeProjection lam * p = p * shapeProjection lam := by
  apply eq_of_tableauAction
  intro μ
  rw [map_mul, map_mul]
  by_cases h : μ = lam
  · subst μ
    rw [shapeProjection_self, one_mul, mul_one]
  rw [shapeProjection_off h, zero_mul, mul_zero]

end LeanSF.QtKostka
