module

public import Papers.QtKostka.StripExtension

/-!
# Content of a horizontal extension

The old occurrences are in bijection with the occurrences of the
corresponding letters in the extension. Total size accounts for the
last letter without any positivity assumption.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {α : Fin (k+1) → ℕ} {u : Fin m → Fin k}

/-- The initial part of a weak composition, retaining all its zero parts. -/
def initialContent (α : Fin (k+1) → ℕ) (a : Fin k) : ℕ := α a.castSucc

/-- Total size splits into the initial sum and the last part. -/
theorem initialContent_total (hα : IsWeakComposition n α) :
    (∑ i, initialContent α i) + α (Fin.last k) = n :=
  (Fin.sum_univ_castSucc α).symm.trans hα

/-- The number of occurrences of an old letter is unchanged. -/
theorem stripWord_count (h : HorizontalStrip μ lam) (u : Fin m → Fin k) (a : Fin k) :
    (Finset.univ.filter fun j => stripWord h u j = a.castSucc).card =
      (Finset.univ.filter fun i => u i = a).card := by
  symm
  apply Finset.card_bij (fun i _ => stripIndex h i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [stripWord_inside, (Finset.mem_filter.mp hi).2]⟩
  · exact fun _ _ _ _ he => stripIndex_injective h he
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    by_cases hin : boxAt lam j ∈ ofPartition μ
    · obtain ⟨i,rfl⟩ := (stripIndex_exists h j).mp hin
      rw [stripWord_inside] at he
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.castSucc_injective k he⟩,rfl⟩
    rw [stripWord_outside h u hin] at he
    exact ((Fin.castSucc_lt_last a).ne he.symm).elim

/-- All content constraints on the extended tableau reduce to the old ones. -/
theorem stripWord_content (h : HorizontalStrip μ lam) (hα : IsWeakComposition n α) :
    HasContent α (stripWord h u) ↔ HasContent (initialContent α) u := by
  constructor
  · intro hw a
    exact (stripWord_count h u a).symm.trans (hw a.castSucc)
  intro hu
  let d : Fin (k+1) → ℕ := fun a =>
    (Finset.univ.filter fun j => stripWord h u j = a).card
  have hd : HasContent d (stripWord h u) := fun _ => rfl
  have he : initialContent d = initialContent α :=
    funext fun a => (stripWord_count h u a).trans (hu a)
  have ht := initialContent_total hd.total
  rw [he] at ht
  intro a
  refine Fin.lastCases ?_ (fun i => congrFun he i) a
  exact Nat.add_left_cancel (ht.trans (initialContent_total hα).symm)

/-- Deletion in the new word recovers precisely the old cells. -/
theorem stripWord_remaining (h : HorizontalStrip μ lam) (u : Fin m → Fin k) :
    remainingCells lam (stripWord h u) = (ofPartition μ).cells := by
  ext p
  by_cases hp : p ∈ ofPartition lam
  · obtain ⟨j,rfl⟩ := exists_boxAt hp
    rw [mem_remainingCells, mem_cells]
    by_cases hj : boxAt lam j ∈ ofPartition μ
    · obtain ⟨i,rfl⟩ := (stripIndex_exists h j).mp hj
      rw [stripWord_inside]
      exact iff_of_true (Fin.castSucc_lt_last _).ne hj
    rw [stripWord_outside h u hj]
    exact iff_of_false (not_not_intro rfl) hj
  exact iff_of_false (fun he => hp (remainingCells_subset _ _ he))
    (fun he => hp ((strip_cells_iff.mp h).1 he))

end LeanSF.QtKostka
