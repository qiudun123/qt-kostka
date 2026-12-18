module

public import Papers.QtKostka.TableauUnitRows

/-!
# Multiplicity spaces cut out by matrix units

In each matrix block we take the image of a single diagonal unit.
The other rows carry canonically isomorphic copies via the remaining
matrix units.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- The corner of a representation at the distinguished tableau of a partition. -/
noncomputable def multiplicitySpace (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) : Submodule (ColorField n) V :=
  LinearMap.range (ρ (tableauUnit (baseTableau lam) (baseTableau lam)))

/-- The distinguished diagonal idempotent fixes its image. -/
theorem multiplicitySpace_fixed (v : multiplicitySpace ρ lam) :
    ρ (tableauUnit (baseTableau lam) (baseTableau lam)) v.val = v.val := by
  obtain ⟨x,hx⟩ := v.property
  rw [← hx, ← Module.End.mul_apply, ← map_mul, tableauUnit_mul]

/-- The coordinate in the multiplicity space obtained from any row. -/
noncomputable def multiplicityEntry
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) (x : SYT lam) :
    V →ₗ[ColorField n] multiplicitySpace ρ lam :=
  (ρ (tableauUnit (baseTableau lam) x)).codRestrict _ fun v => by
    apply LinearMap.mem_range.mpr
    refine ⟨ρ (tableauUnit (baseTableau lam) x) v,?_⟩
    rw [← Module.End.mul_apply, ← map_mul, tableauUnit_mul]

/-- Formula for the underlying vector at a row. -/
theorem multiplicityEntry_val (x : SYT lam) (v : V) :
    (multiplicityEntry ρ x v).val = ρ (tableauUnit (baseTableau lam) x) v := rfl

/-- Inclusion of one copy of the multiplicity space into the ambient module. -/
noncomputable def multiplicityPut
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) (x : SYT lam) :
    multiplicitySpace ρ lam →ₗ[ColorField n] V :=
  (ρ (tableauUnit x (baseTableau lam))).comp (multiplicitySpace ρ lam).subtype

/-- The inclusion is given by the opposite matrix unit. -/
theorem multiplicityPut_apply (x : SYT lam) (v : multiplicitySpace ρ lam) :
    multiplicityPut ρ x v = ρ (tableauUnit x (baseTableau lam)) v.val := rfl

/-- Returning one projected entry gives the corresponding diagonal summand. -/
theorem multiplicityPut_entry (x : SYT lam) (v : V) :
    multiplicityPut ρ x (multiplicityEntry ρ x v) = ρ (tableauUnit x x) v := by
  rw [multiplicityPut_apply, multiplicityEntry_val, ← Module.End.mul_apply,
    ← map_mul, tableauUnit_mul]

end LeanSF.QtKostka
