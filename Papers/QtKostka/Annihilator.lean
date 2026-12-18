module

public import Papers.QtKostka.RefinementSum

/-!
# The annihilator of the lower space

The summation map is adjoint to the inclusion of invariant functions
written in word coordinates. Consequently the orthogonality relation on
the descent fiber transfers to an equality of actual subspaces of words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace
open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The subspace L of Definition 5.5, with the shift by one in its index. -/
noncomputable def lowerSpace (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ)
    (s : ℤ) : Submodule (ColorField n) (ContentFiber μ α D → ColorField n) :=
  (lastSpace μ (s-1) D).map (refinementSum μ D α)

/-- Membership in the lower space requires one genuine G lift. -/
theorem mem_lowerSpace {μ : Nat.Partition n} {D : Finset (Fin n)} {s : ℤ}
    {u : ContentFiber μ α D → ColorField n} :
    u ∈ lowerSpace μ D α s ↔ ∃ g ∈ lastSpace μ (s-1) D, refinementSum μ D α g = u :=
  Submodule.mem_map

/-- The lower spaces are increasing. -/
theorem lowerSpace_mono (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ) :
    Monotone (lowerSpace μ D α) :=
  fun _ _ h => Submodule.map_mono (lastSpace_mono μ D (by omega))

/-- In word coordinates the orthogonal complement of L is precisely the fixed part of F. -/
theorem lowerSpace_dual (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (s : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    orthogonal (lowerSpace μ D α s) =
      LinearMap.range (fixedCoordinates μ ((n.choose 2 : ℤ) - s) D α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  ext u
  rw [mem_orthogonal, LinearMap.mem_range]
  constructor
  · intro hu
    obtain ⟨f, rfl⟩ := fixedCoordinates_surjective μ D hα u
    have hf : f.val ∈ firstSpace μ ((n.choose 2 : ℤ) - s) D := by
      rw [← lastSpace_dual μ D s, mem_orthogonal]
      intro g hg
      rw [← refinementSum_pairing hα f g]
      exact hu _ (mem_lowerSpace.mpr ⟨g, hg, rfl⟩)
    have hv := (mem_blockInvariants.mp f.property).2
    exact ⟨⟨f.val, mem_blockInvariants.mpr ⟨hf, hv⟩⟩, rfl⟩
  · rintro ⟨f, rfl⟩ v hv
    obtain ⟨g, hg, rfl⟩ := mem_lowerSpace.mp hv
    rw [refinementSum_pairing hα]
    have hf := (mem_blockInvariants.mp f.property).1
    rw [← lastSpace_dual μ D s] at hf
    exact mem_orthogonal.mp hf g hg

/-- Lemma 5.6, with the full range, arbitrary weak content and all descent fibers. -/
def LowerAnnihilator : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ),
    IsWeakComposition n α → ∀ s : ℤ,
      let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
      orthogonal (lowerSpace μ D α s) =
        LinearMap.range (fixedCoordinates μ ((n.choose 2 : ℤ) - s) D α)

/-- Includes the extreme cases s = 0 and s = N+1. -/
theorem lowerAnnihilator : LowerAnnihilator := by
  intro n k μ D α hα s
  exact lowerSpace_dual μ D hα s

/-- Last positions of L use the induced order on fixed-content words. -/
noncomputable def lowerLast (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (s : ℤ) : Finset (ContentFiber μ α D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  exact lastPositions (lowerSpace μ D α s)

/-- Membership is precisely strict inequality in the complementary degree. -/
theorem mem_lowerLast {μ : Nat.Partition n} {D : Finset (Fin n)} {s : ℤ}
    (hα : IsWeakComposition n α) (w : ContentFiber μ α D) :
    w ∈ lowerLast μ D α s ↔ (n.choose 2 : ℤ) - s < (fillingDegree μ w.val.val : ℤ) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  have h := congrArg orthogonal (lowerSpace_dual μ D hα s)
  rw [orthogonal_orthogonal] at h
  unfold lowerLast
  rw [h, lastPositions_orthogonal]
  refine (@Finset.mem_compl _ _ _ (contentFiberOrder μ α D).toDecidableEq _).trans ?_
  change w ∉ contentFirstOnFiber μ ((n.choose 2 : ℤ) - s) D α ↔ _
  rw [contentFirstOnFiber_eq μ hα]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]

end LeanSF.QtKostka
