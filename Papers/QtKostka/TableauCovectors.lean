module

public import Papers.QtKostka.TableauEvaluation

/-!
# Intertwiners into a tableau representation

A functional on the diagonal corner extends by reading all the
matrix rows. Restriction and evaluation on the distinguished row
recover the functional exactly.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- The tableau-valued map defined by a linear functional on one corner. -/
noncomputable def tableauFromDual (f : Module.Dual (ColorField n) (multiplicitySpace ρ lam)) :
    V →ₗ[ColorField n] TableauSpace lam :=
  LinearMap.pi fun x => f.comp (multiplicityEntry ρ x)

/-- Read any coordinate of the map coming from a functional. -/
theorem tableauFromDual_apply (f : Module.Dual (ColorField n) (multiplicitySpace ρ lam))
    (v : V) (x : SYT lam) : tableauFromDual f v x = f (multiplicityEntry ρ x v) := rfl

/-- Every such functional gives an intertwiner. -/
theorem tableauFromDual_mem (f : Module.Dual (ColorField n) (multiplicitySpace ρ lam)) :
    tableauFromDual f ∈ heckeHom ρ (tableauAction lam) := by
  apply mem_heckeHom.mpr
  intro p v
  funext x
  rw [tableauFromDual_apply, multiplicityEntry_action, ← tableauEntry_sum]
  simp only [map_sum, map_smul, smul_eq_mul, tableauFromDual_apply]

/-- Restrict to the distinguished row in the multiplicity space. -/
noncomputable def tableauFunctional (F : heckeHom ρ (tableauAction lam)) :
    Module.Dual (ColorField n) (multiplicitySpace ρ lam) where
  toFun v := F.val v.val (baseTableau lam)
  map_add' v w := by rw [Submodule.coe_add, map_add, Pi.add_apply]
  map_smul' c v := by rw [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The dual and the Hom space into the tableau representation identify canonically. -/
noncomputable def tableauDualEvaluation
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) :
    heckeHom ρ (tableauAction lam) ≃ₗ[ColorField n]
      Module.Dual (ColorField n) (multiplicitySpace ρ lam) where
  toFun := tableauFunctional
  invFun f := ⟨tableauFromDual f,tableauFromDual_mem f⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    funext x
    change F.val (ρ (tableauUnit (baseTableau lam) x) v) (baseTableau lam) = F.val v x
    rw [mem_heckeHom.mp F.property, tableauUnit_apply, ite_eq_left rfl]
  right_inv f := by
    apply LinearMap.ext
    intro v
    change f (multiplicityEntry ρ (baseTableau lam) v.val) = f v
    exact congrArg f (Subtype.ext (multiplicitySpace_fixed v))
  map_add' _ _ := by apply LinearMap.ext; intro v; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro v; rfl

end LeanSF.QtKostka
