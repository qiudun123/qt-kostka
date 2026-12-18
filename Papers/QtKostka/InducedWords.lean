module

public import Papers.QtKostka.InducedHom

/-!
# Equivalence of the induced and word representations

Construct maps in both directions by the two independently proved
extension properties. Their composites fix the cyclic vectors and
therefore are identities on the entire modules.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R] {t : R}

/-- The sorted vector belongs to the parabolic invariant subspace. -/
theorem sortedVector_mem (hα : IsWeakComposition n α) (t : R) :
    sortedVector R hα ∈ moduleInvariants α t (wordAction n α t) :=
  mem_moduleInvariants_iff.mpr fun _ hb => parabolic_sorted hα hb

/-- Tensor to word followed by word to tensor fixes every tensor. -/
theorem inducedWords_left (hα : IsWeakComposition n α) (t : R) :
    (wordExtend α (inducedAction n α t) (inducedUnit n α t)).comp
      (inducedMap (sortedVector_mem hα t)) = LinearMap.id := by
  apply inducedHom_ext (comp_mem_heckeHom (wordExtend_mem (inducedUnit_invariant n α t))
    (inducedMap_mem (sortedVector_mem hα t))) (id_mem_heckeHom _)
  rw [LinearMap.comp_apply, inducedMap_unit, wordExtend_sorted, LinearMap.id_apply]

/-- Word to tensor followed by tensor to word fixes every vector. -/
theorem inducedWords_right (hα : IsWeakComposition n α) (t : R) :
    (inducedMap (sortedVector_mem hα t)).comp
      (wordExtend α (inducedAction n α t) (inducedUnit n α t)) = LinearMap.id := by
  have h := comp_mem_heckeHom (inducedMap_mem (sortedVector_mem hα t))
    (wordExtend_mem (inducedUnit_invariant n α t))
  exact (wordHom_eq_extend hα h).trans (by
    rw [LinearMap.comp_apply, wordExtend_sorted, inducedMap_unit]
    exact (wordHom_eq_extend hα (id_mem_heckeHom (wordAction n α t))).symm)

/-- Identification of M^α with the free module on the words of content α. -/
noncomputable def inducedWords (hα : IsWeakComposition n α) (t : R) :
    InducedModule n α t ≃ₗ[R] WordModule R n α :=
  LinearEquiv.ofLinearMap _ _ (inducedWords_right hα t) (inducedWords_left hα t)

/-- The identification respects the action of the full algebra. -/
theorem inducedWords_action (hα : IsWeakComposition n α) (x : Hecke n t)
    (v : InducedModule n α t) :
    inducedWords hα t (inducedAction n α t x v) =
      wordAction n α t x (inducedWords hα t v) :=
  mem_heckeHom.mp (inducedMap_mem (sortedVector_mem hα t)) x v

/-- The prescribed image of one tensor one. -/
theorem inducedWords_unit (hα : IsWeakComposition n α) (t : R) :
    inducedWords hα t (inducedUnit n α t) = sortedVector R hα :=
  inducedMap_unit (sortedVector_mem hα t)

/-- Pure tensors with final entry one correspond to translates of the sorted vector. -/
theorem inducedWords_tensor (hα : IsWeakComposition n α) (x : Hecke n t) :
    inducedWords hα t (inducedTensor α n t x 1) = wordAction n α t x (sortedVector R hα) := by
  rw [← inducedAction_unit, inducedWords_action, inducedWords_unit]

end LeanSF.QtKostka
