module

public import Papers.QtKostka.Annihilator
public import Papers.QtKostka.LastInvariantLift

/-!
# The intermediate output space

The content and the list of simple exchanges are kept explicit. The
inclusions hold for every such list, in particular the one recorded by
the sorting algorithm of the paper.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k l : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {α : Fin k → ℕ} {β : Fin l → ℕ} {s : ℤ} {r : List (Fin (n-1))}

/-- The linear map in the second summand of (74). -/
noncomputable def oppositeSum (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ)
    (r : List (Fin (n-1))) :
    (DescentFiber μ D → ColorField n) →ₗ[ColorField n] (ContentFiber μ α D → ColorField n) :=
  (refinementSum μ D α).comp (oppositeProduct (fiberOperator μ D true) r)

/-- Formula (74) as a sum of subspaces of the word function space. -/
noncomputable def outputSpace (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    Submodule (ColorField n) (ContentFiber μ α D → ColorField n) :=
  lowerSpace μ D α s ⊔ (invariantLast μ s D β).map (oppositeSum μ D α r)

/-- The exact independent inputs producing an arbitrary output vector. -/
theorem mem_outputSpace {w : ContentFiber μ α D → ColorField n} :
    w ∈ outputSpace μ D α β r s ↔
      ∃ f ∈ lastSpace μ (s-1) D, ∃ g ∈ invariantLast μ s D β,
        refinementSum μ D α f + oppositeSum μ D α r g = w := by
  rw [outputSpace, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    obtain ⟨f, hf, rfl⟩ := mem_lowerSpace.mp hu
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hv
    exact ⟨f, hf, g, hg, he⟩
  · rintro ⟨f, hf, g, hg, he⟩
    exact ⟨_, mem_lowerSpace.mpr ⟨f, hf, rfl⟩, _, Submodule.mem_map.mpr ⟨g, hg, rfl⟩, he⟩

/-- The opposite product on a lower-degree representative has image in L. -/
theorem oppositeSum_mem_lower (α : Fin k → ℕ) (r : List (Fin (n-1)))
    {g : DescentFiber μ D → ColorField n} (hg : g ∈ lastSpace μ (s-1) D) :
    oppositeSum μ D α r g ∈ lowerSpace μ D α s :=
  mem_lowerSpace.mpr ⟨_, oppositeProduct_mem_last r hg, rfl⟩

/-- The first inclusion of Theorem 5.7. -/
theorem lowerSpace_le_output (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    lowerSpace μ D α s ≤ outputSpace μ D α β r s := le_sup_left

/-- The second inclusion of Theorem 5.7. -/
theorem output_le_lowerSpace (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    outputSpace μ D α β r s ≤ lowerSpace μ D α (s+1) := by
  apply sup_le (lowerSpace_mono μ D α (by omega))
  intro w hw
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hw
  apply oppositeSum_mem_lower
  rw [add_sub_cancel_right]
  exact (mem_blockInvariants.mp hg).1

/-- Every vector of the second summand belongs to the intermediate space. -/
theorem oppositeSum_mem_output (α : Fin k → ℕ) (r : List (Fin (n-1)))
    {g : DescentFiber μ D → ColorField n} (hg : g ∈ invariantLast μ s D β) :
    oppositeSum μ D α r g ∈ outputSpace μ D α β r s :=
  (le_sup_right : (invariantLast μ s D β).map (oppositeSum μ D α r) ≤
    outputSpace μ D α β r s) (Submodule.mem_map.mpr ⟨g, hg, rfl⟩)

end LeanSF.QtKostka
