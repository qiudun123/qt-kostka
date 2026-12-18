module

public import Papers.QtKostka.SpechtCell

/-!
# The Specht action by left multiplication

Restrict the original multiplication action on the row quotient.
The defining laws are checked directly on arbitrary representatives.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- The induced map on the cyclic subspace. -/
noncomputable def spechtLeft (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    Module.End (ColorField n) (SpechtSpace lam) :=
  (rowCellLeft lam p).restrict (by
    intro v hv
    obtain ⟨q,rfl⟩ := LinearMap.mem_range.mp hv
    exact LinearMap.mem_range.mpr ⟨p*q,(rowCellLeft_apply lam p q).symm⟩)

/-- On representatives this is actual multiplication. -/
theorem spechtLeft_apply (lam : Nat.Partition n) (p q : Hecke n (tau n)) :
    spechtLeft lam p (spechtClass lam q) = spechtClass lam (p*q) :=
  Subtype.ext (rowCellLeft_apply lam p q)

/-- The module structure of the row Specht quotient. -/
noncomputable def spechtAction (lam : Nat.Partition n) :
    Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) (SpechtSpace lam) where
  toFun := spechtLeft lam
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := spechtClass_surjective lam v
    rw [spechtLeft_apply, one_mul, Module.End.one_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := spechtClass_surjective lam v
    rw [Module.End.mul_apply, spechtLeft_apply, spechtLeft_apply, spechtLeft_apply, mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := spechtClass_surjective lam v
    rw [spechtLeft_apply, zero_mul, map_zero, LinearMap.zero_apply]
  map_add' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := spechtClass_surjective lam v
    rw [LinearMap.add_apply, spechtLeft_apply, spechtLeft_apply, spechtLeft_apply, add_mul, map_add]
  commutes' c := by
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := spechtClass_surjective lam v
    rw [spechtLeft_apply, ← Algebra.smul_def, map_smul,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

/-- This formula also fixes the orientation of products of generators. -/
theorem spechtAction_apply (lam : Nat.Partition n) (p q : Hecke n (tau n)) :
    spechtAction lam p (spechtClass lam q) = spechtClass lam (p*q) :=
  spechtLeft_apply lam p q

end LeanSF.QtKostka
