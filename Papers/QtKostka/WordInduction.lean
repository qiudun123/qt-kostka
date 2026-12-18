module

public import Papers.QtKostka.HeckeHom

/-!
# Inducing an intertwiner from a parabolic eigenvector

Extend the transported vectors linearly from the actual word basis.
Every equivariant map must have these values because the sorted vector
is cyclic. Both assertions hold without requiring semisimplicity.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] {t : R} {ρ : Hecke n t →ₐ[R] Module.End R V}
  {f : WordModule R n α →ₗ[R] V} {v : V}

/-- A map on the permutation module respects the action exactly when it respects the word moves. -/
theorem mem_wordHom_iff :
    f ∈ heckeHom (wordAction n α t) ρ ↔
      ∀ i x, f (wordGenerator α t i x) = ρ (generator n t i) (f x) := by
  simp only [mem_heckeHom_iff_generators, wordAction_generator]

/-- Extend the prescribed value at the sorted vector to the full basis. -/
noncomputable def wordExtend (α : Fin k → ℕ) (ρ : Hecke n t →ₐ[R] Module.End R V)
    (v : V) : WordModule R n α →ₗ[R] V :=
  (wordBasis R n α).constr R (wordTransport (fun i => ρ (generator n t i)) v)

/-- The extension at any word is the indicated product applied to v. -/
theorem wordExtend_basis (ρ : Hecke n t →ₐ[R] Module.End R V) (v : V) (w : ContentWords n α) :
    wordExtend α ρ v (wordBasis R n α w) =
      wordTransport (fun i => ρ (generator n t i)) v w := by
  rw [wordExtend, Module.Basis.constr_basis]

/-- The extension recovers its prescribed vector. -/
theorem wordExtend_sorted (hα : IsWeakComposition n α)
    (ρ : Hecke n t →ₐ[R] Module.End R V) (v : V) :
    wordExtend α ρ v (sortedVector R hα) = v := by
  rw [sortedVector, wordExtend_basis, wordTransport_sorted]

/-- The extension of any vector satisfying the parabolic equations respects the full action. -/
theorem wordExtend_mem (hv : v ∈ moduleInvariants α t ρ) :
    wordExtend α ρ v ∈ heckeHom (wordAction n α t) ρ := by
  apply mem_wordHom_iff.mpr
  intro i
  have he : (wordExtend α ρ v).comp (wordGenerator α t i) =
      (ρ (generator n t i)).comp (wordExtend α ρ v) := by
    apply (wordBasis R n α).ext
    intro w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, wordGenerator_basis, map_wordRule,
      wordExtend_basis, wordExtend_basis]
    exact (wordTransport_rule (map_relations ρ) (mem_fixedSpace.mp hv) i w).symm
  exact fun x => DFunLike.congr_fun he x

/-- The sorted vector is carried to a parabolic eigenvector by every equivariant map. -/
theorem wordHom_sorted_mem (hα : IsWeakComposition n α)
    (hf : f ∈ heckeHom (wordAction n α t) ρ) :
    f (sortedVector R hα) ∈ moduleInvariants α t ρ := by
  apply mem_fixedSpace.mpr
  intro i hi
  rw [← mem_wordHom_iff.mp hf i, sortedVector_fixed t hα i hi, map_smul]

/-- The value of an equivariant map at every word, determined by the sorted vector. -/
theorem wordHom_apply (hα : IsWeakComposition n α)
    (hf : f ∈ heckeHom (wordAction n α t) ρ) (w : ContentWords n α) :
    f (wordBasis R n α w) =
      wordTransport (fun i => ρ (generator n t i)) (f (sortedVector R hα)) w := by
  rw [← wordBasis_from_sorted t w, wordTransport, map_oppositeProduct (mem_wordHom_iff.mp hf)]

/-- The full map is the extension of its value at the cyclic vector. -/
theorem wordHom_eq_extend (hα : IsWeakComposition n α)
    (hf : f ∈ heckeHom (wordAction n α t) ρ) :
    f = wordExtend α ρ (f (sortedVector R hα)) := by
  apply (wordBasis R n α).ext
  intro w
  rw [wordExtend_basis, wordHom_apply hα hf]

end LeanSF.QtKostka
