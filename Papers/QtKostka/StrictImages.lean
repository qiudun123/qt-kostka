module

public import Papers.QtKostka.SpechtSorting
public import Papers.QtKostka.BlockProduct

/-!
# The subset recorded by each strictly increasing block

Represent each term in the expansion of a product of elementary
symmetric functions by one subset per factor. The increasing
enumeration recovers the actual surviving word of Lemma 5.1.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- One subset of the alphabet of the prescribed size at each position block. -/
abbrev SubsetFamily (k : ℕ) (β : Fin l → ℕ) :=
  (a : Fin l) → ↥(Finset.univ.powersetCard (β a) : Finset (Finset (Fin k)))

/-- The size of the selected subset in block a. -/
theorem subsetFamily_card (s : SubsetFamily k β) (a : Fin l) : (s a).val.card = β a :=
  (Finset.mem_powersetCard.mp (s a).property).2

/-- Record the image of the word in each of its label blocks. -/
noncomputable def strictImages (hβ : IsWeakComposition n β)
    (w : {v : Fin n → Fin k // BlockStrict β v}) : SubsetFamily k β :=
  fun a => ⟨(labelBlock n β a).image w.val, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.card_image_of_injOn (w.property a).injOn).trans
      (card_labelBlock hβ a)⟩⟩

/-- Place the entries of each selected subset in increasing order. -/
noncomputable def readSubsets (hβ : IsWeakComposition n β) (s : SubsetFamily k β)
    (i : Fin n) : Fin k :=
  let a := (exists_block_letter hβ i).choose
  (s a).val.orderEmbOfFin (subsetFamily_card s a)
    ((blockLabels hβ a).symm ⟨i, (exists_block_letter hβ i).choose_spec⟩)

/-- Identify any entry using the block that contains its position. -/
theorem readSubsets_mem (hβ : IsWeakComposition n β) (s : SubsetFamily k β)
    {i : Fin n} {a : Fin l} (hi : i ∈ labelBlock n β a) :
    readSubsets hβ s i = (s a).val.orderEmbOfFin (subsetFamily_card s a)
      ((blockLabels hβ a).symm ⟨i, hi⟩) := by
  obtain rfl := labelBlock_unique (exists_block_letter hβ i).choose_spec hi
  rfl

/-- These letters form a strictly increasing sequence on each block. -/
theorem readSubsets_strict (hβ : IsWeakComposition n β) (s : SubsetFamily k β) :
    BlockStrict β (readSubsets hβ s) := by
  intro a i hi j hj hij
  rw [readSubsets_mem hβ s hi, readSubsets_mem hβ s hj]
  exact (Finset.orderEmbOfFin _ _).strictMono ((blockLabels hβ a).symm.strictMono hij)

end LeanSF.QtKostka
