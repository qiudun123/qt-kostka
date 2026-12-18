module

public import Papers.QtKostka.StrictImages

/-!
# Bijection between subset families and strict words

Block membership identifies each image of the sorted enumeration.
Conversely, uniqueness of the increasing listing of a subset recovers
the word on its entire interval of positions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- The selected subset is the precise image in each position block. -/
theorem strictImages_read (hβ : IsWeakComposition n β) (s : SubsetFamily k β) :
    strictImages hβ ⟨_,readSubsets_strict hβ s⟩ = s := by
  funext a
  apply Subtype.ext
  change (labelBlock n β a).image (readSubsets hβ s) = (s a).val
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [readSubsets_mem hβ s hi]
    exact Finset.orderEmbOfFin_mem _ _ _
  · rw [Finset.card_image_of_injOn (readSubsets_strict hβ s a).injOn, card_labelBlock hβ,
      subsetFamily_card]

/-- Each strictly increasing block is already the increasing enumeration of its image. -/
theorem read_strictImages (hβ : IsWeakComposition n β) (w : {v : Fin n → Fin k // BlockStrict β v}) :
    readSubsets hβ (strictImages hβ w) = w.val := by
  funext i
  obtain ⟨a,hi⟩ := exists_block_letter hβ i
  let e := blockLabels hβ a
  let f := fun j => w.val (e j).val
  have hf : StrictMono f := fun i j hij =>
    w.property a (e i).property (e j).property (e.strictMono hij)
  have he := Finset.orderEmbOfFin_unique (subsetFamily_card (strictImages hβ w) a)
    (f := f) (fun j => Finset.mem_image.mpr ⟨_,(e j).property,rfl⟩) hf
  rw [readSubsets_mem hβ _ hi, ← he]
  exact congrArg w.val (congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩))

/-- Index choices in an elementary product bijectively by the increasing words. -/
noncomputable def strictImagesEquiv (hβ : IsWeakComposition n β) (k : ℕ) :
    {v : Fin n → Fin k // BlockStrict β v} ≃ SubsetFamily k β where
  toFun := strictImages hβ
  invFun s := ⟨_,readSubsets_strict hβ s⟩
  left_inv w := Subtype.ext (read_strictImages hβ w)
  right_inv := strictImages_read hβ

end LeanSF.QtKostka
