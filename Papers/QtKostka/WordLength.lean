module

public import Papers.QtKostka.InducedWords

/-!
# Minimal expressions of the row permutation

For a word with repetitions, every initial factor in a shortest
expression of the row permutation comes from a strict descent.
In particular the argument rules out an exchange of equal letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α}
  {i : Fin (n-1)} {r : List (Fin (n-1))}

/-- A shortest simple expression for the row reading permutation of a word. -/
def RowReduced (w : Fin n → Fin k) (r : List (Fin (n-1))) : Prop :=
  swapPermutation n r = rowPermutation w ∧
    ∀ s, swapPermutation n s = rowPermutation w → r.length ≤ s.length

/-- Actual minimality and the numerical criterion for the length are equivalent. -/
theorem rowReduced_iff {w : Fin n → Fin k} :
    RowReduced w r ↔ swapPermutation n r = rowPermutation w ∧
      ordinaryInversions w = r.length := by
  refine and_congr_right fun he => ⟨fun hs => ?_, fun hl s h => ?_⟩
  · rw [← leftmostSteps_length]
    exact (leftmostSteps_reduced _ _ he).antisymm (hs _ (swapPermutation_leftmostSteps w))
  · rw [← hl, ← leftmostSteps_length]
    exact leftmostSteps_reduced _ _ h

/-- Sorting by the first available descent gives one such expression. -/
theorem rowReduced_leftmost (w : Fin n → Fin k) : RowReduced w (leftmostSteps w) :=
  ⟨swapPermutation_leftmostSteps w, leftmostSteps_reduced w⟩

/-- Removing the initial transposition multiplies the product by the same transposition. -/
theorem rowPermutation_tail (h : RowReduced w.val (i :: r)) :
    swapPermutation n r = (rowPermutation w.val).trans (positionSwap i) := by
  rw [← h.1, swapPermutation]
  exact Equiv.ext fun a => (Equiv.swap_apply_self _ _ _).symm

/-- A leading simple generator in any reduced expression must undo a strict inversion. -/
theorem RowReduced.fall (h : RowReduced w.val (i :: r)) :
    w.val (largeLetter i) < w.val (smallLetter i) := by
  by_contra! hn
  have hs : standardize w.val (smallLetter i) < standardize w.val (largeLetter i) :=
    (standardize_lt _ _ _).mpr (hn.eq_or_lt.elim (fun e => .inr ⟨e,smallLetter_lt i⟩) Or.inl)
  let T := (swapPermutation n r).symm
  have he : T = (positionSwap i).trans (standardize w.val) := by
    rw [show T = _ from congrArg Equiv.symm (rowPermutation_tail h)]
    rfl
  have hd : T (largeLetter i) < T (smallLetter i) := by
    rw [he, Equiv.trans_apply, Equiv.trans_apply, positionSwap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact hs
  have hb := swapPermutation_bound n r
  have hn' := (rowReduced_iff.mp h).2
  have hT : swapAdjacentPositions i T = ⇑(standardize w.val) := by
    rw [he]
    exact funext fun a => congrArg (standardize w.val) (Equiv.swap_apply_self _ _ a)
  have hc := swapAdjacentPositions_inversions hd
  rw [hT, standardize_ordinaryInversions, show T = (swapPermutation n r).symm from rfl,
    ordinaryInversions_symm] at hc
  rw [List.length_cons] at hn'
  omega

/-- After this exchange the tail is a shortest expression for the new row permutation. -/
theorem RowReduced.tail (h : RowReduced w.val (i :: r)) :
    RowReduced (wordStep i w).val r := by
  have hf := h.fall
  refine rowReduced_iff.mpr ⟨(rowPermutation_tail h).trans
    (rowPermutation_wordStep hf.ne').symm, ?_⟩
  exact Nat.succ.inj ((wordStep_fall hf).trans (rowReduced_iff.mp h).2)

end LeanSF.QtKostka
