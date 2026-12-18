module

public import Papers.QtKostka.SortedDifferences

/-!
# Equality of the two spans of differences

A neighboring difference is a difference of two differences to the
common sorted representative. Conversely the internal descent induction
telescopes a difference to the sorted representative.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The span of neighboring differences from the strictly ascending branch. -/
def stepDifferences (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) R V) : Submodule R V :=
  Submodule.span R {v | ∃ (w : ContentWords n α) (i : Fin (n-1)), Internal β i ∧ w.val (smallLetter i) < w.val (largeLetter i) ∧
    v = B w - B (wordStep i w)}

/-- The span of the first family of the difference basis. -/
def sortedDifferences (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) R V) : Submodule R V :=
  Submodule.span R {v | ∃ w, w ≠ blockSort β w ∧ v = B w - B (blockSort β w)}

/-- Include the zero difference for a word already sorted. -/
theorem mem_sortedDifferences (β : Fin l → ℕ) (B : Module.Basis (ContentWords n α) R V)
    (w : ContentWords n α) : B w - B (blockSort β w) ∈ sortedDifferences β B := by
  by_cases h : w = blockSort β w
  · rw [← h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨w,h,rfl⟩

/-- First difference identity in the manuscript. -/
theorem stepDifference_eq (hβ : IsWeakComposition n β) (B : Module.Basis (ContentWords n α) R V)
    (w : ContentWords n α) {i : Fin (n-1)} (hi : Internal β i) :
    B w - B (wordStep i w) = (B w - B (blockSort β w)) -
      (B (wordStep i w) - B (blockSort β (wordStep i w))) := by
  rw [blockSort_step hβ hi, sub_sub_sub_cancel_right]

/-- Telescoping along the successive strict internal descents. -/
theorem sortedDifference_mem (hβ : IsWeakComposition n β) (B : Module.Basis (ContentWords n α) R V)
    (w : ContentWords n α) : B w - B (blockSort β w) ∈ stepDifferences β B := by
  induction w using blockWord_induction β with
  | done x hx =>
    rw [blockSort_fixed hβ hx, sub_self]
    exact Submodule.zero_mem _
  | step x i hi hf ih =>
    have ha : (wordStep i x).val (smallLetter i) < (wordStep i x).val (largeLetter i) := by
      rw [wordStep_small, wordStep_large]
      exact hf
    have hm : B (wordStep i x) - B x ∈ stepDifferences β B :=
      Submodule.subset_span ⟨wordStep i x,i,hi,ha,by rw [wordStep_twice]⟩
    rw [blockSort_step hβ hi] at ih
    simpa only [sub_sub_sub_cancel_left] using (stepDifferences β B).sub_mem ih hm

/-- The two indicated subspaces in the proof of Lemma 5.1 coincide. -/
theorem stepDifferences_eq_sorted (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) R V) :
    stepDifferences β B = sortedDifferences β B := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,i,hi,_,rfl⟩
    rw [stepDifference_eq hβ B w hi]
    exact (sortedDifferences β B).sub_mem (mem_sortedDifferences _ _ _) (mem_sortedDifferences _ _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,_,rfl⟩
    exact sortedDifference_mem hβ B w

end LeanSF.QtKostka
