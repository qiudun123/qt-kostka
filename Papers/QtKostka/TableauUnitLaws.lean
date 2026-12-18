module

public import Papers.QtKostka.KostkaOrder

/-!
# Matrix-unit identities inside the presented algebra

Faithfulness of the joint tableau action makes the coordinate
identities into equalities of Hecke elements. They can therefore be
used in any representation, even before choosing a module basis.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- A matrix unit acting on a vector in its own shape. -/
theorem tableauUnit_vector (x y : SYT lam) (f : TableauSpace lam) :
    tableauAction lam (tableauUnit x y) f = f y • tableauDelta x := by
  funext z
  rw [tableauUnit_apply, Pi.smul_apply, smul_eq_mul, tableauDelta]
  split_ifs <;> simp

/-- Units in two different shapes have zero product. -/
theorem tableauUnit_cross (x y : SYT lam) (u v : SYT μ) (hne : lam ≠ μ) :
    tableauUnit x y * tableauUnit u v = 0 := by
  apply eq_of_tableauAction
  intro ν
  rw [map_mul, map_zero]
  by_cases h : ν = lam
  · rw [tableauUnit_off u v (fun he => hne (h.symm.trans he)), mul_zero]
  rw [tableauUnit_off x y h, zero_mul]

/-- Matrix units compose when the two middle indices agree. -/
theorem tableauUnit_mul (x y z : SYT lam) :
    tableauUnit x y * tableauUnit y z = tableauUnit x z := by
  apply eq_of_tableauAction
  intro ν
  rw [map_mul]
  by_cases h : ν = lam
  · subst ν
    apply LinearMap.ext
    intro f
    rw [Module.End.mul_apply, tableauUnit_vector x y, tableauUnit_apply, ite_eq_left rfl,
      tableauUnit_vector]
  rw [tableauUnit_off x y h, zero_mul, tableauUnit_off x z h]

/-- Units in the same shape with incompatible indices have zero product. -/
theorem tableauUnit_mismatch (x y u v : SYT lam) (hne : y ≠ u) :
    tableauUnit x y * tableauUnit u v = 0 := by
  apply eq_of_tableauAction
  intro ν
  rw [map_mul, map_zero]
  by_cases h : ν = lam
  · subst ν
    apply LinearMap.ext
    intro f
    rw [Module.End.mul_apply, tableauUnit_vector x y, tableauUnit_apply, ite_eq_right hne,
      zero_smul, LinearMap.zero_apply]
  rw [tableauUnit_off x y h, zero_mul]

/-- The diagonal unit fixes its own delta vector. -/
theorem tableauUnit_delta (x y : SYT lam) :
    tableauAction lam (tableauUnit x y) (tableauDelta y) = tableauDelta x := by
  rw [tableauUnit_vector, show tableauDelta y y = 1 from ite_eq_left rfl, one_smul]

end LeanSF.QtKostka
