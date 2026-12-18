module

public import Papers.QtKostka.SignComponents

/-!
# The direct sum of the sign quotients

The induced map sends a class to all its component classes. The
characterization of its kernel proves injectivity. A lift in each
summand proves surjectivity.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {ι : Type*} {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]
    {U : Fin (n-1) → Module.End R V} {A : ∀ j, Fin (n-1) → Module.End R (W j)}
    {e : V ≃ₗ[R] (∀ j, W j)}

variable [Fintype ι]

/-- Projection to all component quotients at once. -/
noncomputable def signComponentsMap
    (h : ∀ i v j, e (U i v) j = A j i (e v j)) (β : Fin l → ℕ) :
    SignQuotient β U →ₗ[R] (∀ j, SignQuotient β (A j)) :=
  (signRelations β U).liftQ
    (LinearMap.pi fun j => (signRelations β (A j)).mkQ.comp
      ((LinearMap.proj j).comp e.toLinearMap)) (by
        intro v hv
        rw [LinearMap.mem_ker]
        funext j
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((signRelations_components h β v).mp hv j))

/-- The components of a class are the classes of the components. -/
theorem signComponentsMap_apply
    (h : ∀ i v j, e (U i v) j = A j i (e v j)) (β : Fin l → ℕ) (v : V) (j : ι) :
    signComponentsMap h β ((signRelations β U).mkQ v) j =
      (signRelations β (A j)).mkQ (e v j) := rfl

/-- This quotient map is an isomorphism. -/
theorem signComponentsMap_bijective
    (h : ∀ i v j, e (U i v) j = A j i (e v j)) (β : Fin l → ℕ) :
    Function.Bijective (signComponentsMap h β) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨x,rfl⟩ := (signRelations β U).mkQ_surjective v
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (signRelations_components h β x).mpr
    intro j
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun hv j)
  · intro w
    choose v hv using fun j => (signRelations β (A j)).mkQ_surjective (w j)
    refine ⟨(signRelations β U).mkQ (e.symm v),?_⟩
    funext j
    rw [signComponentsMap_apply, LinearEquiv.apply_symm_apply, hv]

/-- The explicit equivalence of the two finite sums. -/
noncomputable def signComponentsEquiv
    (h : ∀ i v j, e (U i v) j = A j i (e v j)) (β : Fin l → ℕ) :
    SignQuotient β U ≃ₗ[R] (∀ j, SignQuotient β (A j)) :=
  LinearEquiv.ofBijective _ (signComponentsMap_bijective h β)

end LeanSF.QtKostka
