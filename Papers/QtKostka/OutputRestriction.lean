module

public import Papers.QtKostka.ColumnOutput

/-!
# Restricting the output vector to its descent fiber

In the full sum over refinements the terms outside the specified fiber
are all zero, since their descent sets strictly contain that of the word.
The remaining sum uses the original fiber representation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {lam μ : Nat.Partition n} {D : Finset (Fin n)}
  {α : Fin k → ℕ} {S : Finset (TableColumn lam)}

/-- On the same word fiber, a refinement can only have the same or a higher descent word. -/
theorem refinement_above_of_ne (w : ContentFiber μ α D) {T : StandardWord n}
    (ht : T ∈ allRefinements w.val) (hne : descents μ T ≠ D) :
    descentKey D < descentKey (descents μ T) := by
  have hd := (refinement_descents μ (mem_allRefinements.mp ht)).1
  rw [w.property] at hd
  exact lt_of_le_of_ne (descentKey_mono hd) ((descentKey_injective n).ne hne.symm)

/-- The sum over all refinements of a lifted function equals its fiber refinement sum. -/
theorem FiberLift.sum_refinements {F : StandardWord n → ColorField n}
    {f : DescentFiber μ D → ColorField n} (h : FiberLift true F f)
    (w : ContentFiber μ α D) :
    (∑ T ∈ allRefinements w.val, F T) = refinementSum μ D α f w := by
  let A := (allRefinements w.val).filter fun T : StandardWord n => descents μ T = D
  have hz : (∑ T ∈ A, F T) = ∑ T ∈ allRefinements w.val, F T := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro T ht he
    exact h.1 T (refinement_above_of_ne w ht fun hd => he (Finset.mem_filter.mpr ⟨ht,hd⟩))
  rw [← hz, refinementSum_apply]
  symm
  apply Finset.sum_bij (fun T _ => T.val)
  · intro T ht
    exact Finset.mem_filter.mpr ⟨mem_allRefinements.mpr (Finset.mem_filter.mp ht).2, T.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro T ht
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨T,hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_allRefinements.mp ht⟩, rfl⟩
  · exact fun T _ => (h.2 T).symm

/-- On the fiber the output is the sum of the two maps of (74) applied to the restrictions. -/
theorem outputValues_restriction (h : HigherFlags μ D S) :
    outputValues μ D S =
      refinementSum μ D (partitionRow lam) (lowerRestriction μ D S) +
        oppositeSum μ D (partitionRow lam) (sortingSteps lam) (upperRestriction μ D S) := by
  obtain ⟨hf,hg⟩ := flagValues_lift h
  funext w
  rw [outputValues, lineValue_output, Finset.sum_add_distrib, hf.sum_refinements w,
    (hg.opposite (sortingSteps lam)).sum_refinements w]
  rfl

/-- Every allowed output vector actually belongs to E. -/
theorem outputValues_mem {s : ℤ} (hs : S ⊆ lowColumns lam s) (h : HigherFlags μ D S) :
    outputValues μ D S ∈ partitionOutput lam μ D s := by
  obtain ⟨hf,hg⟩ := flagRestriction_mem hs h
  exact mem_outputSpace.mpr ⟨_, hf, _, hg, (outputValues_restriction h).symm⟩

/-- Conversely every vector of E can be realized by a single selection of actual columns. -/
theorem outputValues_realize {s : ℤ} {v : ContentFiber μ (partitionRow lam) D → ColorField n}
    (hv : v ∈ partitionOutput lam μ D s) :
    ∃ S ⊆ lowColumns lam s, HigherFlags μ D S ∧ outputValues μ D S = v := by
  obtain ⟨f,hf,g,hg,rfl⟩ := mem_outputSpace.mp hv
  obtain ⟨S,hs,h,hl,hu⟩ := flagRestriction_realize (lam := lam) hf hg
  exact ⟨S,hs,h, by rw [outputValues_restriction h, hl, hu]⟩

end LeanSF.QtKostka
