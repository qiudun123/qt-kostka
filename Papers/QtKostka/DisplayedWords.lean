module

public import Papers.QtKostka.ReadingStatistics
public import Papers.QtKostka.AdmissibleExample
import Mathlib.Tactic.FinCases

/-!
# Reading words with explicitly displayed content

List equality allows a word on a displayed alphabet to be regarded as
an actual word with the row content of a partition, and conversely.
A certificate listing distinct words is complete by the multinomial count.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Identical lists of row sizes imply the same size of the alphabet. -/
theorem alphabetSize_eq (h : List.ofFn α = List.ofFn β) : k = l := by
  simpa only [List.length_ofFn] using congrArg List.length h

/-- A content change by a definitional renumbering of the alphabet. -/
def relabelContent (n : ℕ) (h : List.ofFn α = List.ofFn β) :
    ContentWords n α ≃ ContentWords n β := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  exact Equiv.refl _

/-- Transport preserves the numeral at each occurrence, starting with zero. -/
theorem relabelContent_apply (h : List.ofFn α = List.ofFn β) (w : ContentWords n α) (i : Fin n) :
    ((relabelContent n h w).val i).val = (w.val i).val := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- Every comparison statistic is unaffected. -/
theorem relabelContent_statistics (μ : Nat.Partition n) (h : List.ofFn α = List.ofFn β)
    (w : ContentWords n α) :
    wordStatistics μ (relabelContent n h w).val = wordStatistics μ w.val := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- A list of distinct content words with the correct size is exhaustive. -/
theorem contentList_complete (hα : IsWeakComposition n α) (s : List (Fin n → Fin k))
    (hmem : ∀ w ∈ s, HasContent α w) (hd : s.Nodup)
    (hc : s.length = n.factorial / ∏ i, (α i).factorial) (w : ContentWords n α) :
    w.val ∈ s := by
  let e : ContentWords n α ↪ (Fin n → Fin k) := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : s.toFinset ⊆ Finset.univ.map e := by
    intro v hv
    exact Finset.mem_map.mpr ⟨⟨v,hmem v (List.mem_toFinset.mp hv)⟩,Finset.mem_univ _,rfl⟩
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [Finset.card_map, Finset.card_univ, card_contentWords hα, List.toFinset_card_of_nodup hd, hc])
  rw [← List.mem_toFinset, he]
  exact Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩

end LeanSF.QtKostka
