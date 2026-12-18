module

public import Papers.QtKostka.MultiplicitySpace

/-!
# Reading the multiplicity vectors

The projection maps and inclusions have the expected orthogonality
in all shapes. The coordinate formula for an arbitrary Hecke element
is obtained by applying the matrix row identity.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- A retained coordinate recovers the input. -/
theorem multiplicityEntry_put (x : SYT lam) (v : multiplicitySpace ρ lam) :
    multiplicityEntry ρ x (multiplicityPut ρ x v) = v := by
  apply Subtype.ext
  rw [multiplicityEntry_val, multiplicityPut_apply, ← Module.End.mul_apply,
    ← map_mul, tableauUnit_mul, multiplicitySpace_fixed]

/-- A different row of the same shape has zero entry. -/
theorem multiplicityEntry_other {x y : SYT lam} (h : x ≠ y) (v : multiplicitySpace ρ lam) :
    multiplicityEntry ρ x (multiplicityPut ρ y v) = 0 := by
  apply Subtype.ext
  rw [multiplicityEntry_val, multiplicityPut_apply, ← Module.End.mul_apply,
    ← map_mul, tableauUnit_mismatch _ _ _ _ h, map_zero, LinearMap.zero_apply]
  rfl

/-- An insertion from a different shape makes no contribution. -/
theorem multiplicityEntry_off (x : SYT lam) (y : SYT μ) (h : lam ≠ μ)
    (v : multiplicitySpace ρ μ) :
    multiplicityEntry ρ x (multiplicityPut ρ y v) = 0 := by
  apply Subtype.ext
  rw [multiplicityEntry_val, multiplicityPut_apply, ← Module.End.mul_apply,
    ← map_mul, tableauUnit_cross _ _ _ _ h, map_zero, LinearMap.zero_apply]
  rfl

/-- The entries of the result transform by the actual tableau matrix. -/
theorem multiplicityEntry_action (x : SYT lam) (p : Hecke n (tau n)) (v : V) :
    multiplicityEntry ρ x (ρ p v) =
      ∑ y, tableauEntry p x y • multiplicityEntry ρ y v := by
  apply Subtype.ext
  rw [multiplicityEntry_val, ← Module.End.mul_apply, ← map_mul, tableauUnit_row]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, multiplicityEntry_val]

/-- The inclusions transform by columns of the same tableau matrix. -/
theorem multiplicityPut_action (x : SYT lam) (p : Hecke n (tau n))
    (v : multiplicitySpace ρ lam) :
    ρ p (multiplicityPut ρ x v) =
      ∑ y, tableauEntry p y x • multiplicityPut ρ y v := by
  rw [multiplicityPut_apply, ← Module.End.mul_apply, ← map_mul, tableauUnit_column]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, multiplicityPut_apply]

end LeanSF.QtKostka
