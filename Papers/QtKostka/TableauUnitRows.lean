module

public import Papers.QtKostka.TableauUnitSum

/-!
# Row and column identities for arbitrary elements

Left and right multiplication by a matrix unit read the corresponding
row or column of the tableau matrix. The equalities take place in
the algebra, not merely in a single representation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Matrix entry of a Hecke element on two standard tableaux. -/
noncomputable def tableauEntry (p : Hecke n (tau n)) (x y : SYT lam) : ColorField n :=
  tableauAction lam p (tableauDelta y) x

/-- The action on any vector is given by the entries. -/
theorem tableauEntry_sum (p : Hecke n (tau n)) (x : SYT lam) (f : TableauSpace lam) :
    ∑ y, tableauEntry p x y * f y = tableauAction lam p f x :=
  tableauOperator_sum _ _ _

/-- Read out a row by left multiplication. -/
theorem tableauUnit_row (p : Hecke n (tau n)) (x y : SYT lam) :
    tableauUnit x y * p = ∑ z, tableauEntry p y z • tableauUnit x z := by
  apply eq_of_tableauAction
  intro μ
  rw [map_mul, map_sum]
  by_cases h : μ = lam
  · subst μ
    apply LinearMap.ext
    intro f
    simp only [Module.End.mul_apply, tableauUnit_vector, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_smul, ← Finset.sum_smul, tableauEntry_sum]
  simp only [tableauUnit_off _ _ h, zero_mul, map_smul, smul_zero, Finset.sum_const_zero]

/-- Read out a column by right multiplication. -/
theorem tableauUnit_column (p : Hecke n (tau n)) (x y : SYT lam) :
    p * tableauUnit x y = ∑ z, tableauEntry p z x • tableauUnit z y := by
  apply eq_of_tableauAction
  intro μ
  rw [map_mul, map_sum]
  by_cases h : μ = lam
  · subst μ
    apply LinearMap.ext
    intro f
    rw [Module.End.mul_apply, tableauUnit_vector, map_smul, LinearMap.sum_apply]
    conv_lhs => rhs; rw [← tableauDelta_sum (tableauAction lam p (tableauDelta x))]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_smul, LinearMap.smul_apply, tableauUnit_vector, smul_comm]
    rfl
  simp only [tableauUnit_off _ _ h, mul_zero, map_smul, smul_zero, Finset.sum_const_zero]

end LeanSF.QtKostka
