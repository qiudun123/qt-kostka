module

public import Papers.QtKostka.ContentPositions
public import Papers.QtKostka.GlobalFirst

/-!
# First refinements and the upper bound in the block theorem

The intersection formula uses the fiber as a subtype of the full set of
words, so the same letters and positions occur on both sides. The upper
bound follows by passing to the full polynomial filtration.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module
open scoped Classical

variable {n k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}
  {α : Fin k → ℕ}

/-- The literal intersection equality (46) on the set of all content words. -/
theorem contentFirst_inter (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n)) (α : Fin k → ℕ) :
    (contentFirstOnFiber μ d D α).map (Function.Embedding.subtype _) =
      (contentFirst μ d α).filter (fun w => descents μ w.val = D) := by
  ext w
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(contentFirstOnFiber_iff u).mp hu, u.property⟩
  · rintro ⟨hw, he⟩
    exact ⟨⟨w, he⟩, (contentFirstOnFiber_iff _).mpr hw, rfl⟩

/-- All clauses of Lemma 4.7 for any diagram, content, descent word and integer cutoff. -/
def FirstRefinementLemma : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (α : Fin k → ℕ), IsWeakComposition n α →
    (∀ w : ContentWords n α, ∀ T, IsRefinement α w.val T →
      fillingKey μ (standardize w.val) ≤ fillingKey μ T) ∧
    ∀ (d : ℤ) (D : Finset (Fin n)),
      Function.Injective (fixedCoordinates μ d D α) ∧
      (contentFirstOnFiber μ d D α).map (Function.Embedding.subtype _) =
        (contentFirst μ d α).filter (fun w => descents μ w.val = D)

/-- Least refinement, injectivity of (45), and the two-way intersection formula. -/
theorem firstRefinement : FirstRefinementLemma := by
  intro n k μ α hα
  exact ⟨fun _ _ h => standardize_le_refinement μ h,
    fun d D => ⟨fixedCoordinates_injective μ d D hα, contentFirst_inter μ d D α⟩⟩

/-- The global first position of an invariant witness is its standardized first word. -/
theorem standardize_mem_globalFirst {w : ContentWords n α} (h : w ∈ contentFirst μ d α) :
    standardize w.val ∈ globalFirst μ d := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  obtain ⟨F, hf, hz⟩ := mem_contentFirst.mp h
  unfold globalFirst
  apply mem_firstPositions.mpr
  refine ⟨F.val, (mem_blockInvariants.mp F.property).1, hf, ?_⟩
  intro T ht
  have hα := w.property.total
  let v : ContentWords n α := ⟨underlyingWord hα T, underlyingWord_content hα T⟩
  have hv : IsRefinement α v.val T := underlyingWord_refines hα T
  rw [invariantPolynomials_value F v hv, allWordCoordinates_apply]
  exact hz v ((standardize_le_refinement μ hv).trans_lt ht)

/-- The weight cutoff on words, without imposing a descent set. -/
noncomputable def lowContent (μ : Nat.Partition n) (d : ℤ) (α : Fin k → ℕ) :
    Finset (ContentWords n α) :=
  Finset.univ.filter fun w => (fillingDegree μ w.val : ℤ) ≤ d

/-- The upper inclusion used in the proof of Theorem 4.8. -/
theorem contentFirst_subset (μ : Nat.Partition n) (d : ℤ) (α : Fin k → ℕ) :
    contentFirst μ d α ⊆ lowContent μ d α := by
  intro w hw
  have he := standardize_mem_globalFirst hw
  rw [globalFirst_eq, mem_lowFillings, fillingDegree_standardize] at he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩

/-- The cardinality of the first positions equals the dimension before taking word coordinates. -/
theorem card_contentFirst (μ : Nat.Partition n) (d : ℤ) (hα : IsWeakComposition n α) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (contentFirst μ d α).card = finrank (ColorField n) (invariantPolynomials μ d α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentWords n α) := fixedContentOrder μ α
  unfold contentFirst
  dsimp only
  rw [card_firstPositions]
  exact LinearMap.finrank_range_of_inj (allWordCoordinates_injective μ d hα)

end LeanSF.QtKostka
