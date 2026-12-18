module

public import Papers.QtKostka.TableauAssignment

/-!
# Trailing zero parts of a content

Extend a word along the inclusion of alphabets and remove the trailing
letters using the content equation. The construction also covers empty
diagrams and alphabets.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- A partition followed by any number of zero parts. -/
def PaddedContent (lam : Nat.Partition n) (α : Fin k → ℕ) : Prop :=
  partitionLength lam ≤ k ∧ ∀ a, α a = partitionPaddedRow lam a

/-- Zero additional parts is allowed. -/
theorem paddedContent_rows (lam : Nat.Partition n) : PaddedContent lam (partitionRow lam) :=
  ⟨le_rfl, fun _ => rfl⟩

/-- The shape with a given padded content, when present, is unique. -/
theorem PaddedContent.unique (h : PaddedContent lam α) (g : PaddedContent μ α) : lam = μ :=
  partitionPaddedRow_injective lam μ h.1 g.1 (fun a => (h.2 a).symm.trans (g.2 a))

/-- Positions occupied by a letter in the original alphabet are unchanged. -/
theorem padWord_content (h : PaddedContent lam α) (w : OutputWord lam) :
    HasContent α (fun i => Fin.castLE h.1 (w.val i)) := by
  intro a
  rw [h.2 a]
  by_cases ha : a.val < partitionLength lam
  · let b : Fin (partitionLength lam) := ⟨a.val,ha⟩
    change _ = partitionRow lam b
    rw [← w.property b]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    simp only [Fin.ext_iff, Fin.val_castLE, b]
  · rw [partitionPaddedRow_eq_zero lam (le_of_not_gt ha), Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    exact ha (lt_of_eq_of_lt he.symm (w.val i).isLt)

/-- Any letter that occurs must precede every appended zero part. -/
theorem PaddedContent.letter_lt (h : PaddedContent lam α) (w : ContentWords n α) (i : Fin n) :
    (w.val i).val < partitionLength lam := by
  by_contra! hi
  have hp : 0 < α (w.val i) := by
    rw [← w.property]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [h.2, partitionPaddedRow_eq_zero lam hi] at hp
  exact lt_irrefl _ hp

/-- The restricted word still has the prescribed content. -/
theorem trimWord_content (h : PaddedContent lam α) (w : ContentWords n α) :
    HasContent (partitionRow lam) (fun i => ⟨(w.val i).val, h.letter_lt w i⟩) := by
  intro a
  have he : α (Fin.castLE h.1 a) = partitionRow lam a := h.2 _
  rw [← he, ← w.property]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  simp only [Fin.ext_iff, Fin.val_castLE]

/-- The content-preserving equivalence for trailing zeros. -/
def padWord (h : PaddedContent lam α) : OutputWord lam ≃ ContentWords n α where
  toFun w := ⟨_,padWord_content h w⟩
  invFun w := ⟨_,trimWord_content h w⟩
  left_inv _ := rfl
  right_inv _ := rfl

end LeanSF.QtKostka
