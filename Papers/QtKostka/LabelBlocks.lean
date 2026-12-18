module

public import Papers.QtKostka.Content
public import Papers.QtKostka.ExchangeFamily

/-!
# Labels of blocks of a weak composition

Each label determines its original letter even when some blocks are
empty. Thus every standard filling lies over precisely one word of the
specified content.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Definition 4.4, with the two consecutive labels indexed from zero. -/
def Internal (α : Fin k → ℕ) (i : Fin (n - 1)) : Prop :=
  ∃ a, smallLetter i ∈ labelBlock n α a ∧ largeLetter i ∈ labelBlock n α a

/-- The endpoint of every block is at most the total size. -/
theorem blockEnd_le (hα : IsWeakComposition n α) (a : Fin k) : blockEnd α a ≤ n :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.Iic a)) (f := α)).trans_eq hα

/-- A block has exactly its prescribed multiplicity, including multiplicity zero. -/
theorem card_labelBlock (hα : IsWeakComposition n α) (a : Fin k) :
    (labelBlock n α a).card = α a := by
  have he : (labelBlock n α a).map Fin.valEmbedding =
      Finset.Ico (blockStart α a) (blockEnd α a) := by
    ext i
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem_labelBlock.mp hj
    · intro h
      exact ⟨⟨i, h.2.trans_le (blockEnd_le hα a)⟩, mem_labelBlock.mpr h, rfl⟩
  rw [← Finset.card_map (f := Fin.valEmbedding), he, Nat.card_Ico, blockEnd_eq,
    Nat.add_sub_cancel_left]

/-- The blocks partition the entire standard alphabet. -/
theorem labelBlocks_cover (hα : IsWeakComposition n α) :
    Finset.univ.biUnion (labelBlock n α) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_biUnion, Fintype.card_fin]
  · simp only [card_labelBlock hα]
    exact hα
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun _ ha hb => hab (labelBlock_unique ha hb)

/-- Every standard label comes from some letter of the original word. -/
theorem exists_block_letter (hα : IsWeakComposition n α) (i : Fin n) :
    ∃ a, i ∈ labelBlock n α a := by
  have hi : i ∈ Finset.univ.biUnion (labelBlock n α) := by
    rw [labelBlocks_cover hα]
    exact Finset.mem_univ _
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
  exact ⟨a, ha⟩

/-- Reverse the replacement of letters by the labels in each block. -/
noncomputable def underlyingWord (hα : IsWeakComposition n α) (T : StandardWord n) :
    Fin n → Fin k := fun i => (exists_block_letter hα (T i)).choose

/-- The standard word is a refinement of its underlying word. -/
theorem underlyingWord_refines (hα : IsWeakComposition n α) (T : StandardWord n) :
    IsRefinement α (underlyingWord hα T) T :=
  refinement_iff_mem.mpr fun i => (exists_block_letter hα (T i)).choose_spec

/-- A refinement determines its word uniquely. -/
theorem IsRefinement.underlying_eq {w : Fin n → Fin k} {T : StandardWord n}
    (h : IsRefinement α w T) (hα : IsWeakComposition n α) : underlyingWord hα T = w := by
  funext i
  exact labelBlock_unique (refinement_iff_mem.mp (underlyingWord_refines hα T) i)
    (refinement_iff_mem.mp h i)

/-- The underlying word has exactly the prescribed content. -/
theorem underlyingWord_content (hα : IsWeakComposition n α) (T : StandardWord n) :
    HasContent α (underlyingWord hα T) := by
  intro a
  rw [← card_labelBlock hα a]
  apply Finset.card_bij (fun i _ => T i)
  · intro i hi
    have h := refinement_iff_mem.mp (underlyingWord_refines hα T) i
    rwa [(Finset.mem_filter.mp hi).2] at h
  · exact fun _ _ _ _ h => T.injective h
  · intro j hj
    obtain ⟨i, hi, he⟩ := (underlyingWord_refines hα T a).surjOn hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, he⟩

end LeanSF.QtKostka
