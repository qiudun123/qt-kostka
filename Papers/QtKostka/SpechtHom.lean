module

public import Papers.QtKostka.SpechtRight

/-!
# Hom spaces and Specht multiplicities

The comparison with the seminormal module transports intertwiners.
Thus the dimension of Hom from the original Specht module is the
dimension of the corner explicitly counting the copies.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- Every simple module occurs in the Specht list. -/
theorem HeckeSimple.specht (h : HeckeSimple ρ) :
    ∃ (lam : Nat.Partition n) (e : SpechtSpace lam ≃ₗ[ColorField n] V),
      e.toLinearMap ∈ heckeHom (spechtAction lam) ρ := by
  obtain ⟨lam,e,he⟩ := h.classification
  refine ⟨lam,(spechtTableau lam).trans e,?_⟩
  exact comp_mem_heckeHom he (mem_heckeHom.mpr (spechtTableau_action lam))

/-- The partition labelling a simple representation is unique. -/
theorem spechtShape_unique (e : SpechtSpace lam ≃ₗ[ColorField n] SpechtSpace μ)
    (he : e.toLinearMap ∈ heckeHom (spechtAction lam) (spechtAction μ)) : lam = μ := by
  apply tableauShape_unique (((spechtTableau lam).symm.trans e).trans (spechtTableau μ))
  apply mem_heckeHom.mpr
  intro p v
  change spechtTableau μ (e ((spechtTableau lam).symm (tableauAction lam p v))) = _
  rw [spechtTableau_symm_action, show ∀ a u, e (spechtAction lam a u) = spechtAction μ a (e u)
      from mem_heckeHom.mp he, spechtTableau_action]
  rfl

/-- Changing the source of the Hom space along the proved equivalence. -/
noncomputable def spechtHomEquiv
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) (lam : Nat.Partition n) :
    heckeHom (spechtAction lam) ρ ≃ₗ[ColorField n] heckeHom (tableauAction lam) ρ where
  toFun F := ⟨F.val.comp (spechtTableau lam).symm.toLinearMap,
    comp_mem_heckeHom F.property (mem_heckeHom.mpr (spechtTableau_symm_action lam))⟩
  invFun F := ⟨F.val.comp (spechtTableau lam).toLinearMap,
    comp_mem_heckeHom F.property (mem_heckeHom.mpr (spechtTableau_action lam))⟩
  left_inv F := Subtype.ext (LinearMap.ext fun v => congrArg F.val
    ((spechtTableau lam).symm_apply_apply v))
  right_inv F := Subtype.ext (LinearMap.ext fun v => congrArg F.val
    ((spechtTableau lam).apply_symm_apply v))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The dimension of Hom from a Specht module to the given module. Its direct-sum
multiplicity interpretation is established by the equivariant decomposition. -/
noncomputable def spechtMultiplicity
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) (lam : Nat.Partition n) : ℕ :=
  Module.finrank (ColorField n) (heckeHom (spechtAction lam) ρ)

/-- This dimension equals the number of copies from projection by the diagonal unit. -/
theorem spechtMultiplicity_eq
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) (lam : Nat.Partition n) :
    spechtMultiplicity ρ lam = tableauMultiplicity ρ lam :=
  (spechtHomEquiv ρ lam).finrank_eq.trans (finrank_tableauEvaluation _ _)

end LeanSF.QtKostka
