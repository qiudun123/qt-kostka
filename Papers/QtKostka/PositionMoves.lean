module

public import Papers.QtKostka.SortingSequence

/-!
# Position moves on the words of the permutation module

The letters may repeat and the specified content may have empty blocks.
All moves act on positions of the word, before converting it to a basis
vector of the module.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {i j a b : Fin n}

/-- Move the two entries of a word by transposing the indicated positions. -/
def positionMove (i j : Fin n) (w : ContentWords n α) : ContentWords n α :=
  swapPositions α i j w

/-- The value at each position is transported by the same swap. -/
theorem positionMove_apply (i j : Fin n) (w : ContentWords n α) (a : Fin n) :
    (positionMove i j w).val a = w.val (Equiv.swap i j a) := rfl

/-- Repeating a move undoes it. -/
theorem positionMove_twice (i j : Fin n) (w : ContentWords n α) :
    positionMove i j (positionMove i j w) = w :=
  Subtype.ext (funext fun a => congrArg w.val (Equiv.swap_apply_self i j a))

/-- Equal letters are fixed by the move. -/
theorem positionMove_eq {w : ContentWords n α} (h : w.val i = w.val j) :
    positionMove i j w = w := by
  apply Subtype.ext
  funext a
  rw [positionMove_apply, Equiv.swap_apply_def]
  split_ifs with ha hb
  · exact ha ▸ h.symm
  · exact hb ▸ h
  · rfl

/-- A transposition on the right relabels the endpoints of the move on the left. -/
theorem positionMove_conjugate (i j a b : Fin n) (w : ContentWords n α) :
    positionMove a b (positionMove i j w) =
      positionMove i j (positionMove (Equiv.swap i j a) (Equiv.swap i j b) w) := by
  apply Subtype.ext
  funext c
  exact congrArg w.val ((Equiv.swap i j).injective.map_swap a b c)

/-- Two disjoint moves commute. -/
theorem positionMove_commute (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (w : ContentWords n α) :
    positionMove i j (positionMove a b w) = positionMove a b (positionMove i j w) := by
  rw [positionMove_conjugate a b, Equiv.swap_apply_of_ne_of_ne hia hib,
    Equiv.swap_apply_of_ne_of_ne hja hjb]

/-- Three adjacent moves with the same endpoints satisfy the braid identity. -/
theorem positionMove_braid (hij : i ≠ j) (hja : j ≠ a) (hia : i ≠ a) (w : ContentWords n α) :
    positionMove i j (positionMove j a (positionMove i j w)) =
      positionMove j a (positionMove i j (positionMove j a w)) := by
  apply Subtype.ext
  funext c
  exact congrArg w.val (DFunLike.congr_fun (switch_braid hij hja hia (Equiv.refl _)) c)

/-- The adjacent operation on words of fixed content. -/
def wordStep (i : Fin (n-1)) (w : ContentWords n α) : ContentWords n α :=
  positionMove (smallLetter i) (largeLetter i) w

/-- Agreement with the position swap used in Step 2. -/
theorem wordStep_val (i : Fin (n-1)) (w : ContentWords n α) :
    (wordStep i w).val = swapAdjacentPositions i w.val := rfl

/-- An adjacent step is an involution even when the two entries agree. -/
theorem wordStep_twice (i : Fin (n-1)) (w : ContentWords n α) :
    wordStep i (wordStep i w) = w :=
  positionMove_twice _ _ _

end LeanSF.QtKostka
