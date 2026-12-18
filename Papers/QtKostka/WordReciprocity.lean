module

public import Papers.QtKostka.WordInduction

/-!
# Evaluation at the sorted word

The presentation by words represents the common eigenspace functor
for the generators internal to the prescribed composition.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] {t : R}

/-- Evaluate an intertwiner at the sorted word. -/
noncomputable def wordEvaluation (hα : IsWeakComposition n α)
    (ρ : Hecke n t →ₐ[R] Module.End R V) :
    heckeHom (wordAction n α t) ρ →ₗ[R] moduleInvariants α t ρ where
  toFun f := ⟨f.val (sortedVector R hα), wordHom_sorted_mem hα f.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Sorted evaluation is bijective, with extension given by products of generators. -/
theorem wordEvaluation_bijective (hα : IsWeakComposition n α)
    (ρ : Hecke n t →ₐ[R] Module.End R V) :
    Function.Bijective (wordEvaluation hα ρ) := by
  constructor
  · intro f g h
    have he : f.val (sortedVector R hα) = g.val (sortedVector R hα) :=
      congrArg Subtype.val h
    exact Subtype.ext ((wordHom_eq_extend hα f.property).trans
      ((congrArg (wordExtend α ρ) he).trans (wordHom_eq_extend hα g.property).symm))
  · intro v
    exact ⟨⟨wordExtend α ρ v.val, wordExtend_mem v.property⟩,
      Subtype.ext (wordExtend_sorted hα ρ v.val)⟩

/-- Frobenius reciprocity on the permutation basis, valid over any commutative ring. -/
noncomputable def wordReciprocity (hα : IsWeakComposition n α)
    (ρ : Hecke n t →ₐ[R] Module.End R V) :
    heckeHom (wordAction n α t) ρ ≃ₗ[R] moduleInvariants α t ρ :=
  LinearEquiv.ofBijective _ (wordEvaluation_bijective hα ρ)

/-- The forward map sends a homomorphism to its value at the cyclic vector. -/
theorem wordReciprocity_apply (hα : IsWeakComposition n α)
    (ρ : Hecke n t →ₐ[R] Module.End R V) (f : heckeHom (wordAction n α t) ρ) :
    (wordReciprocity hα ρ f).val = f.val (sortedVector R hα) := rfl

/-- The inverse sends an invariant vector to its unique equivariant extension. -/
theorem wordReciprocity_symm_apply (hα : IsWeakComposition n α)
    (ρ : Hecke n t →ₐ[R] Module.End R V) (v : moduleInvariants α t ρ) :
    ((wordReciprocity hα ρ).symm v).val = wordExtend α ρ v.val := by
  have he : (wordReciprocity hα ρ).symm v =
      ⟨wordExtend α ρ v.val, wordExtend_mem v.property⟩ :=
    (wordReciprocity hα ρ).symm_apply_eq.mpr
      (Subtype.ext (wordExtend_sorted hα ρ v.val).symm)
  exact congrArg Subtype.val he

end LeanSF.QtKostka
