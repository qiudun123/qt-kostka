module

public import Papers.QtKostka.WordNeighbors

/-!
# Comparisons for overlapping position pairs

On a weakly decreasing triple, exchanging a strictly decreasing pair
leaves a strict fall at the other index. After exchanging there as well
the first pair contains exactly the former entries of the other pair.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α} {i j : Fin (n-1)}

/-- For the left and right neighboring moves the two outside letters keep their values. -/
theorem outside_entries (h : i.val + 1 = j.val) (w : ContentWords n α) :
    (wordStep j w).val (smallLetter i) = w.val (smallLetter i) ∧
    (wordStep i w).val (largeLetter j) = w.val (largeLetter j) := by
  have he : largeLetter i = smallLetter j := Fin.ext h
  have hl := smallLetter_lt i
  rw [he] at hl
  have hr := smallLetter_lt j
  have hf := hl.trans hr
  simp only [wordStep, he, positionMove_apply, Equiv.swap_apply_of_ne_of_ne hl.ne hf.ne,
    Equiv.swap_apply_of_ne_of_ne hf.ne' hr.ne', and_self]

/-- The second comparison in a possible braid move is strictly decreasing. -/
theorem StepsOverlap.next_fall (h : StepsOverlap i j)
    (hi : w.val (largeLetter i) ≤ w.val (smallLetter i))
    (hj : w.val (largeLetter j) < w.val (smallLetter j)) :
    (wordStep j w).val (largeLetter i) < (wordStep j w).val (smallLetter i) := by
  rcases h with h | h
  · have he : largeLetter i = smallLetter j := Fin.ext h
    rw [he] at hi
    rw [(outside_entries h w).1, he, wordStep_small]
    exact hj.trans_le hi
  · have he : largeLetter j = smallLetter i := Fin.ext h
    rw [← he] at hi
    rw [(outside_entries h w).2, ← he, wordStep_large]
    exact hi.trans_lt hj

/-- The former ordered pair at i appears at j after the first two moves. -/
theorem StepsOverlap.transport (h : StepsOverlap i j) (w : ContentWords n α) :
    (wordStep i (wordStep j w)).val (smallLetter j) = w.val (smallLetter i) ∧
    (wordStep i (wordStep j w)).val (largeLetter j) = w.val (largeLetter i) := by
  rcases h with h | h
  · have he : largeLetter i = smallLetter j := Fin.ext h
    rw [(outside_entries h (wordStep j w)).2, wordStep_large, ← he, wordStep_large,
      (outside_entries h w).1]
    exact ⟨rfl,rfl⟩
  · have he : largeLetter j = smallLetter i := Fin.ext h
    rw [(outside_entries h (wordStep j w)).1, wordStep_small, he, wordStep_small,
      (outside_entries h w).2]
    exact ⟨rfl,rfl⟩

/-- The third exchange of a strict triple also removes one inversion. -/
theorem StepsOverlap.last_fall (h : StepsOverlap i j)
    (hi : w.val (largeLetter i) < w.val (smallLetter i)) :
    (wordStep i (wordStep j w)).val (largeLetter j) <
      (wordStep i (wordStep j w)).val (smallLetter j) := by
  rw [(h.transport w).1, (h.transport w).2]
  exact hi

/-- After the first two moves a former equality is transported to the neighboring pair. -/
theorem StepsOverlap.last_equal (h : StepsOverlap i j)
    (hi : w.val (smallLetter i) = w.val (largeLetter i)) :
    (wordStep i (wordStep j w)).val (smallLetter j) =
      (wordStep i (wordStep j w)).val (largeLetter j) := by
  rw [(h.transport w).1, (h.transport w).2]
  exact hi

/-- A fall gives the strict induction bound on word length. -/
theorem wordStep_less (h : w.val (largeLetter i) < w.val (smallLetter i)) :
    ordinaryInversions (wordStep i w).val < ordinaryInversions w.val :=
  (Nat.lt_succ_self _).trans_eq (wordStep_fall h)

end LeanSF.QtKostka
