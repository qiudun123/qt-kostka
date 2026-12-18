module

public import Papers.QtKostka.QuotientPairing
public import Papers.QtKostka.GradedCount
public import Papers.QtKostka.Annihilator

/-!
# Perfect pairing on invariant words

The fixed space of the graded module is a quotient of the actual fixed
vectors in F. Its dual is L at the next level modulo L at the current
level. We compute the duality map using the word coordinates (45).
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module
open scoped Classical

variable {n k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {α : Fin k → ℕ} {d s : ℤ}

/-- Simple generator notation on the quotient at degree d. -/
noncomputable abbrev firstGraded (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :=
  layerGenerators (firstSpace_stable μ D d) (firstSpace_stable μ D (d-1))

/-- The canonical surjection onto invariant classes at degree d. -/
noncomputable abbrev firstFixedProjection (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ)
    (α : Fin k → ℕ) : invariantFirst μ d D α →ₗ[ColorField n] fixedSpace α (tau n) (firstGraded μ D d) :=
  fixedLayerProjection α (tau n) (firstSpace_stable μ D d) (firstSpace_stable μ D (d-1))

/-- This projection is onto by the explicit lift of Lemma 4.5. -/
theorem firstFixedProjection_surjective (μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℤ) (α : Fin k → ℕ) : Function.Surjective (firstFixedProjection μ D d α) :=
  fixedLayerProjection_surjective α (fiberOperator_relations μ D false) _ _

/-- The kernel is represented in word coordinates by the preceding fixed subspace. -/
theorem fixedProjection_ker_image (μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℤ) (α : Fin k → ℕ) :
    (LinearMap.ker (firstFixedProjection μ D d α)).map (fixedCoordinates μ d D α) =
      LinearMap.range (fixedCoordinates μ (d-1) D α) := by
  ext u
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    obtain ⟨hp, hv⟩ := mem_blockInvariants.mp f.property
    have hq := (layerProjection_eq_zero (Q := firstSpace μ (d-1) D)
      (⟨f.val, hp⟩ : firstSpace μ d D)).mp h
    exact ⟨⟨f.val, mem_blockInvariants.mpr ⟨hq, hv⟩⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    have hv : f.val ∈ invariantFirst μ d D α := invariantFirst_mono μ D α (by omega) f.property
    refine ⟨⟨f.val, hv⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
    exact (layerProjection_eq_zero (Q := firstSpace μ (d-1) D)
      (⟨f.val, (mem_blockInvariants.mp hv).1⟩ : firstSpace μ d D)).mpr
      (mem_blockInvariants.mp f.property).1

/-- Both annihilator equalities after identifying the kernel in (45). -/
theorem wordLayer_annihilators (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    lowerSpace μ D α (s+1) = orthogonal ((LinearMap.ker (firstFixedProjection μ D d α)).map
        (fixedCoordinates μ d D α)) ∧
      lowerSpace μ D α s = orthogonal (LinearMap.range (fixedCoordinates μ d D α)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h₁ := lowerSpace_dual μ D hα (s+1)
  have h₀ := lowerSpace_dual μ D hα s
  rw [show (n.choose 2 : ℤ) - (s+1) = d-1 by omega] at h₁
  rw [show (n.choose 2 : ℤ) - s = d by omega] at h₀
  dsimp only
  rw [fixedProjection_ker_image, ← h₁, ← h₀, orthogonal_orthogonal, orthogonal_orthogonal]
  exact ⟨rfl, rfl⟩

/-- The space L at the next level modulo L at the current level. -/
abbrev LowerLayer (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ) (s : ℤ) :=
  Layer (lowerSpace μ D α (s+1)) (lowerSpace μ D α s)

/-- Duality on word coordinates for the domain of the sorting map. -/
noncomputable def wordLayerPairing (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (hs : s = (n.choose 2 : ℤ) - d) :
    LowerLayer μ D α s ≃ₗ[ColorField n] Dual (ColorField n) (fixedSpace α (tau n) (firstGraded μ D d)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact quotientDualEquiv (fixedCoordinates_injective μ d D hα)
    (firstFixedProjection_surjective μ D d α)
    (wordLayer_annihilators μ D hα hs).1 (wordLayer_annihilators μ D hα hs).2

/-- Values on representatives are given by the unweighted word pairing. -/
theorem wordLayerPairing_apply (hα : IsWeakComposition n α) (hs : s = (n.choose 2 : ℤ) - d)
    (g : lowerSpace μ D α (s+1)) (f : invariantFirst μ d D α) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    wordLayerPairing μ D hα hs (layerProjection _ (lowerSpace μ D α s) g)
      (firstFixedProjection μ D d α f) =
      pairing (ColorField n) _ (fixedCoordinates μ d D α f) g.val := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact quotientDualEquiv_apply (fixedCoordinates_injective μ d D hα)
    (firstFixedProjection_surjective μ D d α)
    (wordLayer_annihilators μ D hα hs).1 (wordLayer_annihilators μ D hα hs).2 g f

end LeanSF.QtKostka
