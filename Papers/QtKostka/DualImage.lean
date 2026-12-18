module

public import Papers.QtKostka.SortingClass
public import Papers.QtKostka.OutputLast

/-!
# Image of the dual sorting map

Under the explicit pairings, the image consists of the projections of
the vectors in E. The kernel on E is precisely L, so this image has the
claimed dimension without any further assumption on the generators.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n k l : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {α : Fin k → ℕ} {β : Fin l → ℕ} {d s : ℤ} {r : List (Fin (n-1))}

/-- The natural map of E into the quotient of the two lower spaces. -/
noncomputable def outputClass (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    outputSpace μ D α β r s →ₗ[ColorField n] LowerLayer μ D α s :=
  (layerProjection _ _).comp (Submodule.inclusion (output_le_lowerSpace μ D α β r s))

/-- Its zero representatives are exactly the members of L. -/
theorem outputClass_eq_zero (u : outputSpace μ D α β r s) :
    outputClass μ D α β r s u = 0 ↔ u.val ∈ lowerSpace μ D α s :=
  layerProjection_eq_zero (Submodule.inclusion (output_le_lowerSpace μ D α β r s) u)

/-- In submodule form, the kernel is the image of the specified inclusion. -/
theorem outputClass_ker (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    LinearMap.ker (outputClass μ D α β r s) =
      LinearMap.range (Submodule.inclusion (lowerSpace_le_output μ D α β r s)) := by
  ext u
  rw [LinearMap.mem_ker, outputClass_eq_zero, LinearMap.mem_range]
  exact ⟨fun hu => ⟨⟨u.val, hu⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact v.property⟩

/-- Each output has the same quotient class as its second summand. -/
theorem outputClass_representative (u : outputSpace μ D α β r s) :
    ∃ g : invariantLast μ s D β, outputClass μ D α β r s u =
      layerProjection _ (lowerSpace μ D α s) (oppositeWord α r g) := by
  obtain ⟨f, hf, g, hg, he⟩ := mem_outputSpace.mp u.property
  let v : outputSpace μ D α β r s := ⟨oppositeSum μ D α r g, oppositeSum_mem_output α r hg⟩
  refine ⟨⟨g, hg⟩, ?_⟩
  change outputClass μ D α β r s u = outputClass μ D α β r s v
  rw [← sub_eq_zero, ← map_sub, outputClass_eq_zero]
  change u.val - oppositeSum μ D α r g ∈ lowerSpace μ D α s
  rw [← he, add_sub_cancel_right]
  exact mem_lowerSpace.mpr ⟨f, hf, rfl⟩

/-- Exact equality of the two images inside the same quotient of word functions. -/
theorem dualSorting_range (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (β : Fin l → ℕ) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) :
    LinearMap.range (dualSorting μ D hα β r hs) = LinearMap.range (outputClass μ D α β r s) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨g, rfl⟩ := lastFixedProjection_surjective μ D s β w
    rw [dualSorting_apply]
    exact ⟨⟨_, oppositeSum_mem_output α r g.property⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨g, hg⟩ := outputClass_representative u
    exact ⟨lastFixedProjection μ D s β g, (dualSorting_apply hα r hs g).trans hg.symm⟩

/-- Quotient dimension in additive form, so that there is no truncation. -/
theorem finrank_outputClass (μ : Nat.Partition n) (D : Finset (Fin n))
    (α : Fin k → ℕ) (β : Fin l → ℕ) (r : List (Fin (n-1))) (s : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (LinearMap.range (outputClass μ D α β r s)) +
      finrank (ColorField n) (lowerSpace μ D α s) =
      finrank (ColorField n) (outputSpace μ D α β r s) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := (outputClass μ D α β r s).finrank_range_add_finrank_ker
  rw [outputClass_ker, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)] at h
  exact h

end LeanSF.QtKostka
