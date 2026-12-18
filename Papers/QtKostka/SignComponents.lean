module

public import Papers.QtKostka.SortingElement

/-!
# Sign relations in a finite direct sum

Both projections and inclusions preserve the relations. Summing the
inclusions proves the converse to componentwise membership without any
choice of basis in the summands.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {ι : Type*} {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]
    {U : Fin (n-1) → Module.End R V} {A : ∀ j, Fin (n-1) → Module.End R (W j)}
    {e : V ≃ₗ[R] (∀ j, W j)}

/-- A map commuting with the generators carries every sign relation to a sign relation. -/
theorem map_signRelations {Z : Type*} [AddCommGroup Z] [Module R Z]
    {B : Fin (n-1) → Module.End R Z} (f : V →ₗ[R] Z)
    (hf : ∀ i v, f (U i v) = B i (f v)) (β : Fin l → ℕ) :
    signRelations β U ≤ (signRelations β B).comap f := by
  apply signRelations_le.mpr
  intro i hi v
  rw [Submodule.mem_comap, map_add, hf]
  exact signRelations_le.mp (le_refl (signRelations β B)) i hi _

/-- The inclusions transported through a direct sum decomposition intertwine generators. -/
theorem single_intertwines (h : ∀ i v j, e (U i v) j = A j i (e v j)) (j : ι)
    (i : Fin (n-1)) (w : W j) :
    e.symm (Pi.single j (A j i w)) = U i (e.symm (Pi.single j w)) := by
  apply e.injective
  funext a
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]
  by_cases ha : a = j
  · subst a
    rw [Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha, map_zero]

/-- Sign relations on the direct sum are precisely tuples of sign relations. -/
theorem signRelations_components [Fintype ι]
    (h : ∀ i v j, e (U i v) j = A j i (e v j)) (β : Fin l → ℕ) (v : V) :
    v ∈ signRelations β U ↔ ∀ j, e v j ∈ signRelations β (A j) := by
  constructor
  · intro hv j
    exact map_signRelations (U := U) (B := A j) ((LinearMap.proj j).comp e.toLinearMap)
      (fun i x => h i x j) β hv
  · intro hv
    have hs : ∑ j, e.symm (Pi.single j (e v j)) = v := by
      rw [← map_sum, LinearMap.sum_single_apply, LinearEquiv.symm_apply_apply]
    rw [← hs]
    apply Submodule.sum_mem
    intro j _
    exact map_signRelations (U := A j) (B := U)
      (e.symm.toLinearMap.comp (LinearMap.single R W j))
      (single_intertwines h j) β (hv j)

/-- Componentwise characterization of the source of the sorting map. -/
theorem fixedSpace_components (h : ∀ i v j, e (U i v) j = A j i (e v j))
    (α : Fin k → ℕ) (t : R) (v : V) :
    v ∈ fixedSpace α t U ↔ ∀ j, e v j ∈ fixedSpace α t (A j) := by
  simp only [mem_fixedSpace, BlockFixed]
  constructor
  · intro hv j i hi
    rw [← h, hv i hi, map_smul]
    rfl
  · intro hv i hi
    apply e.injective
    funext j
    rw [h, map_smul]
    exact hv j i hi

end LeanSF.QtKostka
