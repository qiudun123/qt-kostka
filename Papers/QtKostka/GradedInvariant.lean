module

public import Papers.QtKostka.GradedAction

/-!
# Invariants of successive quotients

We work with the ambient fixed subspaces used to state the counting
formulas. Rank-nullity for their canonical projection applies because
every fixed class has a fixed representative by the parabolic lift.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module

variable {n k : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {U : Fin (n - 1) → Module.End R V} {P Q : Submodule R V}

/-- An invariant element of P as a vector of P. -/
def fixedRepresentative (α : Fin k → ℕ) (t : R) (U : Fin (n - 1) → Module.End R V)
    (P : Submodule R V) : blockInvariants α t U P →ₗ[R] P :=
  Submodule.inclusion (fun _ h => (mem_blockInvariants.mp h).1)

/-- The projection from the invariant part of P to fixed classes. -/
noncomputable def fixedLayerProjection (α : Fin k → ℕ) (t : R)
    (hp : GeneratorStable U P) (hq : GeneratorStable U Q) :
    blockInvariants α t U P →ₗ[R] fixedSpace α t (layerGenerators hp hq) :=
  ((layerProjection P Q).comp (fixedRepresentative α t U P)).codRestrict _ (by
    intro v
    apply mem_fixedSpace.mpr
    intro i hi
    rw [LinearMap.comp_apply, layerGenerators_apply, ← map_smul]
    exact congrArg (layerProjection P Q) (Subtype.ext ((mem_blockInvariants.mp v.property).2 i hi)))

/-- Inclusion of an earlier fixed subspace. -/
def fixedSubspaceInclusion (α : Fin k → ℕ) (t : R) (U : Fin (n - 1) → Module.End R V)
    (h : Q ≤ P) : blockInvariants α t U Q →ₗ[R] blockInvariants α t U P :=
  Submodule.inclusion fun _ hv =>
    mem_blockInvariants.mpr ⟨h (mem_blockInvariants.mp hv).1, (mem_blockInvariants.mp hv).2⟩

/-- The kernel of projection is exactly the image of the preceding fixed space. -/
theorem ker_fixedLayerProjection (α : Fin k → ℕ) (t : R)
    (hp : GeneratorStable U P) (hq : GeneratorStable U Q) (h : Q ≤ P) :
    LinearMap.ker (fixedLayerProjection α t hp hq) =
      LinearMap.range (fixedSubspaceInclusion α t U h) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hv
    have hqv : v.val ∈ Q :=
      (layerProjection_eq_zero (Q := Q) (fixedRepresentative α t U P v)).mp (congrArg Subtype.val hv)
    exact ⟨⟨v.val, mem_blockInvariants.mpr ⟨hqv, (mem_blockInvariants.mp v.property).2⟩⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    apply Subtype.ext
    exact (layerProjection_eq_zero (Q := Q) (fixedRepresentative α t U P
      (fixedSubspaceInclusion α t U h u))).mpr (mem_blockInvariants.mp u.property).1

section Color

variable {Y : Type*} [AddCommGroup Y] [Module (ColorField n) Y]
  {A : Fin (n - 1) → Module.End (ColorField n) Y} {F G : Submodule (ColorField n) Y}

/-- All fixed classes have representatives in the original invariant part. -/
theorem fixedLayerProjection_surjective (α : Fin k → ℕ)
    (ha : TypeAHecke.Relations n (tau n) A) (hf : GeneratorStable A F) (hg : GeneratorStable A G) :
    Function.Surjective (fixedLayerProjection α (tau n) hf hg) := by
  intro w
  have hw := mem_fixedSpace.mp w.property
  obtain ⟨v, hv, he⟩ := invariant_lift (restrictedGenerators_relations ha hf)
    (layerProjection F G) (fun i _ v => (layerGenerators_apply hf hg i v).symm)
    hw (layerProjection_surjective F G w.val)
  refine ⟨⟨v.val, mem_blockInvariants.mpr ⟨v.property, ?_⟩⟩, Subtype.ext hv⟩
  intro i hi
  exact congrArg Subtype.val (he i hi)

/-- Additive dimension formula for the invariant part of a subquotient. -/
theorem finrank_fixedLayer [Module.Finite (ColorField n) Y] (α : Fin k → ℕ)
    (ha : TypeAHecke.Relations n (tau n) A) (hf : GeneratorStable A F) (hg : GeneratorStable A G)
    (h : G ≤ F) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (fixedSpace α (tau n) (layerGenerators hf hg)) +
      finrank (ColorField n) (blockInvariants α (tau n) A G) =
      finrank (ColorField n) (blockInvariants α (tau n) A F) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hi : Function.Injective (fixedSubspaceInclusion α (tau n) A h) :=
    fun _ _ he => by
      have hv := congrArg Subtype.val he
      exact Subtype.ext hv
  have eq := (fixedLayerProjection α (tau n) hf hg).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fixedLayerProjection_surjective α ha hf hg),
    finrank_top, ker_fixedLayerProjection α (tau n) hf hg h, LinearMap.finrank_range_of_inj hi] at eq
  exact eq

end Color

end LeanSF.QtKostka
