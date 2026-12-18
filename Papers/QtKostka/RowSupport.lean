module

public import Papers.QtKostka.RowIdeal

/-!
# Support of the row symmetrizer on matrix blocks

Projection of the row sum onto a given shape is nonzero precisely
when that shape has tableaux of the given content. This comparison
does not assume any normalization of the row element.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- A block vanishes on an algebra element exactly when its projection is zero. -/
theorem shapeProjection_mul_zero (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    shapeProjection lam * p = 0 ↔ tableauAction lam p = 0 := by
  constructor
  · intro he
    have hp := congrArg (tableauAction lam) he
    rwa [map_mul, shapeProjection_self, one_mul, map_zero] at hp
  intro he
  apply eq_of_tableauAction
  intro μ
  rw [map_mul, map_zero]
  by_cases h : μ = lam
  · rw [h, he, mul_zero]
  rw [shapeProjection_off h, zero_mul]

/-- If a row element acts by zero then every corresponding invariant is zero. -/
theorem rowSymmetrizer_annihilates (hα : IsWeakComposition n α)
    (hz : tableauAction lam (rowSymmetrizer n α (tau n)) = 0) :
    moduleInvariants α (tau n) (tableauAction lam) = ⊥ := by
  have hp := (shapeProjection_mul_zero lam _).mpr hz
  have hw := (rowSymmetrizer_zero _ hα _).mp hp
  apply eq_bot_iff.mpr
  intro v hv
  have he := mem_heckeHom.mp (wordExtend_mem hv) (shapeProjection lam)
    (sortedVector (ColorField n) hα)
  rw [hw, map_zero, wordExtend_sorted hα, shapeProjection_self, Module.End.one_apply] at he
  exact he.symm

/-- Vanishing of the row sum on a fixed block is equivalent to Kostka vanishing. -/
theorem rowSymmetrizer_support (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    tableauAction lam (rowSymmetrizer n α (tau n)) = 0 ↔ kostkaCount lam α = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [← finrank_tableauInvariants lam hα, Submodule.finrank_eq_zero]
  refine ⟨rowSymmetrizer_annihilates hα, fun he => ?_⟩
  apply LinearMap.ext
  intro v
  have hv := rowSymmetrizer_fixed (tableauAction lam) hα v
  rw [he] at hv
  exact hv

/-- The row element at a partition is nonzero on its own tableau block. -/
theorem rowSymmetrizer_self (lam : Nat.Partition n) :
    tableauAction lam (rowSymmetrizer n (partitionRow lam) (tau n)) ≠ 0 := by
  rw [Ne, rowSymmetrizer_support lam (rows_total lam), kostkaCount_self]
  exact one_ne_zero

/-- Only dominating partitions can support the row element. -/
theorem rowSymmetrizer_dominance
    (h : tableauAction μ (rowSymmetrizer n (partitionRow lam) (tau n)) ≠ 0) :
    partitionDominanceLE lam μ :=
  kostkaCount_dominance (mt (rowSymmetrizer_support μ (rows_total lam)).mpr h)

end LeanSF.QtKostka
