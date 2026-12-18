module

public import Papers.QtKostka.HeckeHom
public import Papers.QtKostka.LastInvariantLift

/-!
# Restriction and the full Hecke action

Make the module assertions for the two spaces of lifts explicit.
The generator equations hold on the ambient fiber and the image is
identified before taking invariants.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)} {s : ℤ} {rev : Bool}

/-- The actual space of lifts is stable under every algebra element. -/
theorem liftSpace_submodule (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) (rev : Bool) :
    ∀ a, ∀ v ∈ liftSpace μ D s rev, fillingAction μ rev a v ∈ liftSpace μ D s rev := by
  rw [← generatorStable_iff]
  simp only [fillingAction_generator]
  exact liftSpace_stable μ D s rev

/-- The action on the entire subspace of lifts. -/
noncomputable def liftSpaceAction (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) (rev : Bool) :
    Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) (liftSpace μ D s rev) :=
  TypeAHecke.lift (restrictedGenerators_relations (fillingOperator_relations μ rev)
    (liftSpace_stable μ D s rev))

/-- The inclusion of the space of lifts intertwines the actions. -/
theorem liftSpace_inclusion (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) (rev : Bool) :
    (liftSpace μ D s rev).subtype ∈
      heckeHom (liftSpaceAction μ D s rev) (fillingAction μ rev) := by
  rw [mem_heckeHom_iff_generators]
  intro i v
  rw [liftSpaceAction, lift_generator, fillingAction_generator]
  rfl

/-- Restriction intertwines all elements, in particular in the upper restriction equation. -/
theorem restrictLift_hom (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) (rev : Bool) :
    restrictLift μ D s rev ∈ heckeHom (liftSpaceAction μ D s rev) (fiberAction μ D rev) := by
  rw [mem_heckeHom_iff_generators]
  intro i v
  rw [liftSpaceAction, lift_generator, fiberAction_generator]
  exact restrictLift_commute i v

/-- The image of the restriction map for either choice of vanishing condition. -/
theorem restrictLift_range (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) (rev : Bool) :
    LinearMap.range (restrictLift μ D s rev) =
      if rev then lastSpace μ s D else firstSpace μ s D := by
  unfold restrictLift
  rw [LinearMap.range_comp,Submodule.range_subtype]
  cases rev <;> rfl

/-- Taking the fixed part of the lift space is intersection with the fixed part
of the full polynomial filtration. -/
theorem liftSpace_invariants {k : ℕ} {α : Fin k → ℕ} (hα : IsWeakComposition n α)
    (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) (rev : Bool) :
    blockInvariants α (tau n) (fillingOperator μ rev) (liftSpace μ D s rev) =
      liftSpace μ D s rev ⊓ invariantPolynomials μ s α := by
  rw [← polynomialInvariants_eq μ hα rev]
  ext v
  rw [mem_blockInvariants,Submodule.mem_inf,mem_blockInvariants]
  exact ⟨fun h => ⟨h.1, (mem_liftSpace.mp h.1).1, h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩


end LeanSF.QtKostka
