module

public import Papers.QtKostka.SignComponentsMap

/-!
# Decomposing the image of the sorting map

The same chronological product acts in each summand. On the quotient,
its image on fixed vectors corresponds to the product of the component
images, with no injectivity assumption on the sorting maps.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {ι : Type*} {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]
    {U : Fin (n-1) → Module.End R V} {A : ∀ j, Fin (n-1) → Module.End R (W j)}
    {e : V ≃ₗ[R] (∀ j, W j)}

/-- Each component evaluates the identical sequence of sorting factors. -/
theorem sortingOperator_components (h : ∀ i v j, e (U i v) j = A j i (e v j))
    (t : R) (r : List (Fin (n-1))) (v : V) (j : ι) :
    e (sortingOperator t U r v) j = sortingOperator t (A j) r (e v j) := by
  induction r generalizing v with
  | nil => rfl
  | cons i r ih =>
    rw [sortingOperator, sortingOperator, Module.End.mul_apply, Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, h]

variable [Fintype ι]

/-- Simultaneous evaluation on all the component classes. -/
theorem sortingMap_components (h : ∀ i v j, e (U i v) j = A j i (e v j))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (t : R) (r : List (Fin (n-1)))
    (v : fixedSpace α t U) (j : ι) :
    signComponentsMap h β (sortingMap α β t U r v) j =
      sortingMap α β t (A j) r ⟨e v.val j, (fixedSpace_components h α t v.val).mp v.property j⟩ := by
  exact congrArg (signRelations β (A j)).mkQ (sortingOperator_components h t r v.val j)

/-- The induced map on sorting images. -/
noncomputable def sortingComponentsMap (h : ∀ i v j, e (U i v) j = A j i (e v j))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (t : R) (r : List (Fin (n-1))) :
    LinearMap.range (sortingMap α β t U r) →ₗ[R]
      (∀ j, LinearMap.range (sortingMap α β t (A j) r)) where
  toFun v j := ⟨signComponentsMap h β v.val j, by
    obtain ⟨x,hx⟩ := v.property
    rw [← hx, sortingMap_components]
    exact LinearMap.mem_range_self _ _⟩
  map_add' v w := funext fun j => Subtype.ext (congrFun
    (map_add (signComponentsMap h β) v.val w.val) j)
  map_smul' c v := funext fun j => Subtype.ext (congrFun
    (map_smul (signComponentsMap h β) c v.val) j)

/-- Every tuple of image classes can be lifted simultaneously to one fixed vector. -/
theorem sortingComponentsMap_bijective (h : ∀ i v j, e (U i v) j = A j i (e v j))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (t : R) (r : List (Fin (n-1))) :
    Function.Bijective (sortingComponentsMap h α β t r) := by
  constructor
  · intro v w he
    exact Subtype.ext ((signComponentsMap_bijective h β).1
      (funext fun j => congrArg Subtype.val (congrFun he j)))
  · intro w
    choose v hv using fun j => (w j).property
    let x : fixedSpace α t U :=
      ⟨e.symm (fun j => (v j).val), (fixedSpace_components h α t _).mpr (by
        rw [LinearEquiv.apply_symm_apply]
        exact fun j => (v j).property)⟩
    refine ⟨⟨sortingMap α β t U r x, LinearMap.mem_range_self _ _⟩,?_⟩
    funext j
    apply Subtype.ext
    change signComponentsMap h β (sortingMap α β t U r x) j = (w j).val
    rw [sortingMap_components, ← hv j]
    exact congrArg (sortingMap α β t (A j) r) (Subtype.ext
      (congrFun (e.apply_symm_apply (fun a => (v a).val)) j))

end LeanSF.QtKostka
