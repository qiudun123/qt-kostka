module

public import Papers.QtKostka.InducedAction

/-!
# Extending a parabolic eigenvector to the induced module

A scalar multiple of the eigenvector can be acted on by any element
of the full algebra. This gives a balanced bilinear map, so it factors
uniquely through the tensor product and intertwines the actions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] {t : R} {ρ : Hecke n t →ₐ[R] Module.End R V}
  {v : V} {f : InducedModule n α t →ₗ[R] V}

/-- The orbit of a parabolic eigenvector gives a balanced map. -/
theorem inducedOrbit_balanced (hv : v ∈ moduleInvariants α t ρ) :
    ParabolicBalanced α (ρ.toLinearMap.compl₂ (LinearMap.toSpanSingleton R V v)) := by
  intro x b hb a
  change ρ (x*b) (a • v) = ρ x ((trivialCharacter n t b * a) • v)
  rw [map_mul, Module.End.mul_apply, map_smul, mem_moduleInvariants_iff.mp hv b hb,
    smul_smul, mul_comm a]

/-- The unique homomorphism taking one tensor one to the given vector. -/
noncomputable def inducedMap (hv : v ∈ moduleInvariants α t ρ) :
    InducedModule n α t →ₗ[R] V :=
  inducedLift (inducedOrbit_balanced hv)

/-- Orbit formula on all pure tensors. -/
theorem inducedMap_tensor (hv : v ∈ moduleInvariants α t ρ) (x : Hecke n t) (a : R) :
    inducedMap hv (inducedTensor α n t x a) = ρ x (a • v) :=
  inducedLift_apply _ _ _

/-- In particular the map takes the tensor generator to the prescribed value. -/
theorem inducedMap_unit (hv : v ∈ moduleInvariants α t ρ) :
    inducedMap hv (inducedUnit n α t) = v := by
  rw [inducedUnit, inducedMap_tensor, map_one, Module.End.one_apply, one_smul]

/-- Equivariance follows from the action by left multiplication. -/
theorem inducedMap_mem (hv : v ∈ moduleInvariants α t ρ) :
    inducedMap hv ∈ heckeHom (inducedAction n α t) ρ := by
  intro x
  have he : (inducedMap hv).comp (inducedAction n α t x) = (ρ x).comp (inducedMap hv) := by
    apply induced_ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inducedAction_tensor, inducedMap_tensor,
      inducedMap_tensor, map_mul, Module.End.mul_apply]
  exact fun z => DFunLike.congr_fun he z

/-- The image of one tensor one satisfies all parabolic equations. -/
theorem inducedHom_unit_mem (hf : f ∈ heckeHom (inducedAction n α t) ρ) :
    f (inducedUnit n α t) ∈ moduleInvariants α t ρ := by
  apply mem_moduleInvariants_iff.mpr
  intro b hb
  rw [← mem_heckeHom.mp hf, mem_moduleInvariants_iff.mp (inducedUnit_invariant n α t) b hb,
    map_smul]

/-- Two intertwiners agreeing on the tensor generator are equal. -/
theorem inducedHom_ext {g : InducedModule n α t →ₗ[R] V}
    (hf : f ∈ heckeHom (inducedAction n α t) ρ)
    (hg : g ∈ heckeHom (inducedAction n α t) ρ)
    (he : f (inducedUnit n α t) = g (inducedUnit n α t)) : f = g := by
  apply induced_ext
  intro x
  rw [← inducedAction_unit, mem_heckeHom.mp hf, mem_heckeHom.mp hg, he]

end LeanSF.QtKostka
