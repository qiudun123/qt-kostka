module

public import Papers.QtKostka.InducedMaps

/-!
# The two isomorphisms in the proof of Lemma 4.11

Both the induced module and the restricted character module here are
defined independently of the word basis. Restricting a homomorphism
to one tensor a and then evaluating at one yields its cyclic value.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R V W X : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X] {t : R}

/-- The identity map respects any representation. -/
theorem id_mem_heckeHom (ρ : Hecke n t →ₐ[R] Module.End R V) :
    LinearMap.id ∈ heckeHom ρ ρ := fun _ _ => rfl

/-- Compositions preserve Hecke equivariance. -/
theorem comp_mem_heckeHom {ρ : Hecke n t →ₐ[R] Module.End R V}
    {σ : Hecke n t →ₐ[R] Module.End R W} {π : Hecke n t →ₐ[R] Module.End R X}
    {f : V →ₗ[R] W} {g : W →ₗ[R] X} (hg : g ∈ heckeHom σ π)
    (hf : f ∈ heckeHom ρ σ) : g.comp f ∈ heckeHom ρ π := by
  intro a v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_heckeHom.mp hf, mem_heckeHom.mp hg]

/-- The composite isomorphism, evaluated at the tensor generator. -/
noncomputable def inducedEvaluation (α : Fin k → ℕ)
    (ρ : Hecke n t →ₐ[R] Module.End R V) :
    heckeHom (inducedAction n α t) ρ ≃ₗ[R] moduleInvariants α t ρ where
  toFun f := ⟨f.val (inducedUnit n α t), inducedHom_unit_mem f.property⟩
  invFun v := ⟨inducedMap v.property, inducedMap_mem v.property⟩
  left_inv f := Subtype.ext (inducedHom_ext (inducedMap_mem (inducedHom_unit_mem f.property))
    f.property (inducedMap_unit (inducedHom_unit_mem f.property)))
  right_inv v := Subtype.ext (inducedMap_unit v.property)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Frobenius reciprocity with the actual parabolic subalgebra. -/
noncomputable def inducedReciprocity (α : Fin k → ℕ)
    (ρ : Hecke n t →ₐ[R] Module.End R V) :
    heckeHom (inducedAction n α t) ρ ≃ₗ[R] parabolicHom α ρ :=
  (inducedEvaluation α ρ).trans (parabolicEvaluation α ρ).symm

/-- Restrict an induced homomorphism to the canonical copy of the character. -/
theorem inducedReciprocity_apply (ρ : Hecke n t →ₐ[R] Module.End R V)
    (f : heckeHom (inducedAction n α t) ρ) (a : R) :
    (inducedReciprocity α ρ f).val a = f.val (inducedTensor α n t 1 a) := by
  rw [inducedTensor_scalar, map_smul]
  rfl

/-- The composite with evaluation at one has the required value on every homomorphism. -/
theorem inducedEvaluation_apply (ρ : Hecke n t →ₐ[R] Module.End R V)
    (f : heckeHom (inducedAction n α t) ρ) :
    (parabolicEvaluation α ρ (inducedReciprocity α ρ f)).val = f.val (inducedUnit n α t) := by
  rw [parabolicEvaluation_apply, inducedReciprocity_apply]
  rfl

end LeanSF.QtKostka
