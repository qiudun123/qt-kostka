module

public import Papers.QtKostka.SpechtAction

/-!
# The distinguished row line on the matching block

The corresponding Kostka number is one. A nonzero output of the
row sum therefore spans its entire invariant line. An arbitrary
multiple of the row sum is tested on this one vector.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- A nonzero output of the row element in the matching shape. -/
noncomputable def rowSeed (lam : Nat.Partition n) : TableauSpace lam :=
  tableauAction lam (rowSymmetrizer n (partitionRow lam) (tau n))
    (rowSymmetrizer_vector lam).choose

/-- Nonvanishing is proved using the actual regular-module embedding. -/
theorem rowSeed_ne (lam : Nat.Partition n) : rowSeed lam ≠ 0 :=
  (rowSymmetrizer_vector lam).choose_spec

/-- The row parabolic invariant space is exactly the line of this vector. -/
theorem rowSeed_span (lam : Nat.Partition n) :
    Submodule.span (ColorField n) {rowSeed lam} =
      moduleInvariants (partitionRow lam) (tau n) (tableauAction lam) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro v (rfl : v = rowSeed lam)
    exact rowSymmetrizer_fixed _ (rows_total lam) _
  rw [finrank_span_singleton (rowSeed_ne lam), finrank_tableauInvariants lam (rows_total lam),
    kostkaCount_self]

/-- The annihilator of the distinguished vector is the defining Specht kernel. -/
theorem rowSeed_zero (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    spechtClass lam p = 0 ↔ tableauAction lam p (rowSeed lam) = 0 := by
  rw [spechtClass_zero, row_cell_kernel, map_mul]
  constructor
  · intro h
    exact DFunLike.congr_fun h (rowSymmetrizer_vector lam).choose
  intro h
  apply LinearMap.ext
  intro v
  have hv := rowSymmetrizer_fixed (tableauAction lam) (rows_total lam) v
  rw [← rowSeed_span, Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  rw [Module.End.mul_apply, ← hc, map_smul, h, smul_zero, LinearMap.zero_apply]

/-- The cyclic map to the tableau realization. -/
noncomputable def rowSeedMap (lam : Nat.Partition n) :
    Hecke n (tau n) →ₗ[ColorField n] TableauSpace lam :=
  (tableauAction lam).toLinearMap.flip (rowSeed lam)

/-- Every tableau vector is in the orbit of the seed. -/
theorem rowSeedMap_surjective (lam : Nat.Partition n) : Function.Surjective (rowSeedMap lam) :=
  (tableau_simple lam).2 _ (rowSeed_ne lam)

/-- Equality of the two submodules of relations. -/
theorem spechtClass_ker (lam : Nat.Partition n) :
    LinearMap.ker (spechtClass lam) = LinearMap.ker (rowSeedMap lam) := by
  ext p
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact rowSeed_zero lam p

end LeanSF.QtKostka
