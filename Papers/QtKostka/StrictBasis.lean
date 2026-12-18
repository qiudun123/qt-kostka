module

public import Papers.QtKostka.StrictSelector

/-!
# The strict classes as a basis

Inverting the coordinate selector proves both spanning and linear
independence in one step. The two inverses are exhibited as linear
maps on the entire quotient and coordinate space.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {i : Fin (n-1)}

/-- Linear combinations of exactly the indicated classes. -/
noncomputable def strictLift (β : Fin l → ℕ) (U : Fin (n-1) → Module.End K V)
    (B : Module.Basis (ContentWords n α) K V) :
    (StrictWords n α β → K) →ₗ[K] SignQuotient β U :=
  (strictCoordinates K n α β).constr K fun w => signClass β U B w.val

omit [CharP K 2] in
/-- Lifting one coordinate gives the corresponding class. -/
theorem strictLift_basis (U : Fin (n-1) → Module.End K V)
    (B : Module.Basis (ContentWords n α) K V) (x : StrictWords n α β) :
    strictLift β U B (strictCoordinates K n α β x) = signClass β U B x.val := by
  rw [strictLift, Module.Basis.constr_basis]

/-- The selector is a left inverse on all coordinates. -/
theorem IsWordAction.selector_lift (h : IsWordAction B t U) (hβ : IsWeakComposition n β) :
    (h.selector hβ).comp (strictLift β U B) = LinearMap.id := by
  apply (strictCoordinates K n α β).ext
  intro x
  rw [LinearMap.comp_apply, strictLift_basis, h.selector_class, blockSort_fixed hβ x.property.weak,
    strictValue, dite_eq_left x.property, LinearMap.id_apply]

/-- For every word, selecting and then lifting recovers its class. -/
theorem IsWordAction.lift_class (h : IsWordAction B t U)
    (ht : 1 < n → 1+t ≠ 0) (hβ : IsWeakComposition n β) (w : ContentWords n α) :
    strictLift β U B (h.selector hβ (signClass β U B w)) = signClass β U B w := by
  rw [h.selector_class, strictValue]
  split_ifs with he
  · rw [strictLift_basis]
    exact (h.class_sort hβ w).symm
  · rw [map_zero, h.class_zero ht hβ he]

/-- Selecting and then lifting is the identity on the whole quotient. -/
theorem IsWordAction.lift_selector (h : IsWordAction B t U)
    (ht : 1 < n → 1+t ≠ 0) (hβ : IsWeakComposition n β) :
    (strictLift β U B).comp (h.selector hβ) = LinearMap.id := by
  have he : ((strictLift β U B).comp (h.selector hβ)).comp (signRelations β U).mkQ =
      (signRelations β U).mkQ := by
    apply B.ext
    exact h.lift_class ht hβ
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (signRelations β U).mkQ_surjective v
  exact DFunLike.congr_fun he x

/-- The basis of Lemma 5.1 for any realization with the prescribed action formula. -/
noncomputable def IsWordAction.strictBasis (h : IsWordAction B t U)
    (ht : 1 < n → 1+t ≠ 0) (hβ : IsWeakComposition n β) :
    Module.Basis (StrictWords n α β) K (SignQuotient β U) :=
  (strictCoordinates K n α β).map
    (LinearEquiv.ofLinearMap _ _ (h.lift_selector ht hβ) (h.selector_lift hβ))

/-- The basis is made up of the actual quotient classes, with unit normalization. -/
theorem IsWordAction.strictBasis_apply (h : IsWordAction B t U)
    (ht : 1 < n → 1+t ≠ 0) (hβ : IsWeakComposition n β) (x : StrictWords n α β) :
    h.strictBasis ht hβ x = signClass β U B x.val := by
  rw [IsWordAction.strictBasis, Module.Basis.map_apply]
  exact strictLift_basis U B x

end LeanSF.QtKostka
