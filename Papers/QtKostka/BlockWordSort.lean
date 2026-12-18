module

public import Papers.QtKostka.BlockOrder

/-!
# Sorting a word inside the blocks of another composition

Induction on the number of ordinary inversions gives the successive
exchanges of Lemma 5.1 and the length bound needed in (71).
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
  {w v : ContentWords n α}

/-- Repeatedly remove a strict internal inversion, stopping exactly at blockwise increase. -/
theorem blockWord_induction (β : Fin l → ℕ) {P : ContentWords n α → Prop}
    (done : ∀ x, BlockWeak β x.val → P x)
    (step : ∀ x i, Internal β i → x.val (largeLetter i) < x.val (smallLetter i) →
      P (wordStep i x) → P x) (w : ContentWords n α) : P w := by
  generalize he : ordinaryInversions w.val = m
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hw : BlockWeak β w.val
    · exact done w hw
    obtain ⟨i,hi,hf⟩ := not_blockWeak hw
    exact step w i hi hf (ih _ (wordStep_less hf |>.trans_eq he) _ rfl)

/-- Existence of a sorted representative with length at most that of the input. -/
theorem sortedRepresentative (β : Fin l → ℕ) (w : ContentWords n α) :
    ∃ v, WordRearranges β w v ∧ BlockWeak β v.val ∧
      ordinaryInversions v.val ≤ ordinaryInversions w.val := by
  induction w using blockWord_induction β with
  | done x hx => exact ⟨x, wordRearranges_refl _ _, hx, le_rfl⟩
  | step x i hi hf ih =>
    obtain ⟨v,hv,hs,hl⟩ := ih
    exact ⟨v,(wordRearranges_step x hi).trans hv,hs,hl.trans (wordStep_less hf).le⟩

/-- Sort each β-block weakly increasingly, keeping the actual word of content α. -/
noncomputable def blockSort (β : Fin l → ℕ) (w : ContentWords n α) : ContentWords n α :=
  (sortedRepresentative β w).choose

/-- Sorting only moves letters within their initial blocks. -/
theorem blockSort_rearranges (β : Fin l → ℕ) (w : ContentWords n α) :
    WordRearranges β w (blockSort β w) := (sortedRepresentative β w).choose_spec.1

/-- Each block of the result is weakly increasing. -/
theorem blockSort_weak (β : Fin l → ℕ) (w : ContentWords n α) :
    BlockWeak β (blockSort β w).val := (sortedRepresentative β w).choose_spec.2.1

/-- Sorting never increases the number of inversions. -/
theorem blockSort_length (β : Fin l → ℕ) (w : ContentWords n α) :
    ordinaryInversions (blockSort β w).val ≤ ordinaryInversions w.val :=
  (sortedRepresentative β w).choose_spec.2.2

/-- A sorted word is its own representative. -/
theorem blockSort_fixed (hβ : IsWeakComposition n β) (hw : BlockWeak β w.val) :
    blockSort β w = w :=
  ((blockSort_rearranges β w).eq hw (blockSort_weak β w) hβ).symm

/-- The same sorted representative is obtained throughout each orbit. -/
theorem WordRearranges.sort_eq (h : WordRearranges β w v) (hβ : IsWeakComposition n β) :
    blockSort β w = blockSort β v :=
  ((blockSort_rearranges β w).symm.trans (h.trans (blockSort_rearranges β v))).eq
    (blockSort_weak β w) (blockSort_weak β v) hβ

/-- Swapping two internal neighbors preserves the result of sorting. -/
theorem blockSort_step (hβ : IsWeakComposition n β) {i : Fin (n-1)} (hi : Internal β i)
    (w : ContentWords n α) : blockSort β (wordStep i w) = blockSort β w :=
  ((wordRearranges_step w hi).sort_eq hβ).symm

/-- Repeating the sort leaves every word unchanged after the first pass. -/
theorem blockSort_twice (hβ : IsWeakComposition n β) (w : ContentWords n α) :
    blockSort β (blockSort β w) = blockSort β w := blockSort_fixed hβ (blockSort_weak β w)

end LeanSF.QtKostka
