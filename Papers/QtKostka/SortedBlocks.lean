module

public import Papers.QtKostka.BlockWordSort

/-!
# Repetitions in the blockwise sorted representative

The admissibility test from the placement table detects repeated
entries also for words. In sorted blocks it is enough to look for
adjacent equal letters. This identifies the surviving indices.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
  {w v : ContentWords n α}

/-- Reordering the entries within blocks preserves distinctness. -/
theorem WordRearranges.distinct (h : WordRearranges β w v)
    (hw : BlockDistinct β (Fin.val ∘ w.val)) : BlockDistinct β (Fin.val ∘ v.val) := by
  obtain ⟨σ, hs, he⟩ := wordRearranges_iff.mp h
  intro a i hi j hj hij
  apply σ.injective
  apply hw a ((hs a _).mp hi) ((hs a _).mp hj)
  simpa only [Function.comp_apply, he] using hij

/-- In sorted blocks, distinctness of letters is the same as strict increase. -/
theorem blockStrict_iff_distinct (hw : BlockWeak β w.val) :
    BlockStrict β w.val ↔ BlockDistinct β (Fin.val ∘ w.val) := by
  constructor
  · intro h a i hi j hj he
    exact (h a).injOn hi hj (Fin.ext he)
  · intro hd a i hi j hj hij
    exact (hw a hi hj hij.le).lt_of_ne fun he =>
      hij.ne (hd a hi hj (congrArg Fin.val he))

/-- The repeated-letter condition of the last paragraph of the proof of Lemma 5.1. -/
theorem sorted_repeat_iff (hw : BlockWeak β w.val) :
    ¬ BlockDistinct β (Fin.val ∘ w.val) ↔
      ∃ i, Internal β i ∧ w.val (smallLetter i) = w.val (largeLetter i) := by
  rw [← blockStrict_iff_distinct hw]
  refine ⟨hw.repeated, ?_⟩
  rintro ⟨i,hi,he⟩ h
  exact (blockStrict_iff.mp h i hi).ne he

/-- Sorting produces a strictly increasing word exactly when every block was repetition free. -/
theorem blockSort_strict_iff (β : Fin l → ℕ) (w : ContentWords n α) :
    BlockStrict β (blockSort β w).val ↔ BlockDistinct β (Fin.val ∘ w.val) := by
  rw [blockStrict_iff_distinct (blockSort_weak _ _)]
  exact ⟨(blockSort_rearranges β w).symm.distinct, (blockSort_rearranges β w).distinct⟩

/-- An internal equality rules out a strict representative, even before sorting. -/
theorem blockSort_not_strict {i : Fin (n-1)} (hi : Internal β i)
    (he : w.val (smallLetter i) = w.val (largeLetter i)) :
    ¬ BlockStrict β (blockSort β w).val := by
  obtain ⟨a,hs,hl⟩ := hi
  exact fun h => (smallLetter_lt i).ne
    ((blockSort_strict_iff _ _).mp h a hs hl (congrArg Fin.val he))

/-- Indices of the classes occurring in the statement of Lemma 5.1. -/
abbrev StrictWords (n : ℕ) (α : Fin k → ℕ) (β : Fin l → ℕ) :=
  {w : ContentWords n α // BlockStrict β w.val}

end LeanSF.QtKostka
