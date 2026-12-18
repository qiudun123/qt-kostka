module

public import Papers.QtKostka.LeftmostSort
public import Papers.QtKostka.RowColumnRanks

/-!
# The recorded sequence and its permutation

If the indices are i₁ through iᵤ in chronological order, the original
positions, read after the sort, give sᵢ₁ ⋯ sᵢᵤ. The inverse product is
the one used on the permutation module.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ}

/-- The product of the simple transpositions in the listed order. -/
def swapPermutation (n : ℕ) : List (Fin (n-1)) → StandardWord n
  | [] => Equiv.refl _
  | i :: r => (swapPermutation n r).trans (positionSwap i)

/-- Execute the list by interchanging neighboring places in order. -/
def executeSwaps : List (Fin (n-1)) → (Fin n → Fin k) → (Fin n → Fin k)
  | [], w => w
  | i :: r, w => executeSwaps r (swapAdjacentPositions i w)

/-- Original indices recorded after the prescribed interchanges. -/
theorem executeSwaps_eq (r : List (Fin (n-1))) (w : Fin n → Fin k) :
    executeSwaps r w = w ∘ swapPermutation n r := by
  induction r generalizing w with
  | nil => rfl
  | cons i r ih => rw [executeSwaps, ih, swapPermutation]; rfl

/-- Concatenation respects the order of multiplication of the simple factors. -/
theorem swapPermutation_append (n : ℕ) (r s : List (Fin (n-1))) :
    swapPermutation n (r ++ s) = (swapPermutation n s).trans (swapPermutation n r) := by
  induction r with
  | nil => rfl
  | cons i r ih => rw [List.cons_append, swapPermutation, ih, swapPermutation]; rfl

/-- Reversal takes the inverse because each simple factor is an involution. -/
theorem swapPermutation_reverse (n : ℕ) (r : List (Fin (n-1))) :
    swapPermutation n r.reverse = (swapPermutation n r).symm := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.reverse_cons, swapPermutation_append, ih, swapPermutation, swapPermutation,
      swapPermutation]
    rfl

/-- The sorted sequence of indices is the stable row permutation. -/
theorem swapPermutation_leftmostSteps (w : Fin n → Fin k) :
    swapPermutation n (leftmostSteps w) = rowPermutation w := by
  induction w using leftmost_induction with
  | done v h =>
    rw [leftmostSteps_done h, swapPermutation, rowPermutation, standardize_of_monotone h]
    rfl
  | next v h ih =>
    rw [leftmostSteps_next h, swapPermutation, ih, rowPermutation, rowPermutation,
      standardize_swapAdjacentPositions (nextFall_spec h).1.ne']
    apply Equiv.ext
    intro a
    exact Equiv.swap_apply_self (smallLetter (nextFall h)) (largeLetter (nextFall h))
      ((standardize v).symm a)

/-- At termination the resulting word is weakly increasing. -/
theorem executeSwaps_monotone (w : Fin n → Fin k) :
    Monotone (executeSwaps (leftmostSteps w) w) := by
  rw [executeSwaps_eq, swapPermutation_leftmostSteps, rowPermutation]
  intro i j hij
  by_contra! he
  have h := (standardize_lt w _ _).mpr (.inl he)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact hij.not_gt h

/-- The output has the same multiplicities even when some letters never occur. -/
theorem executeSwaps_content {α : Fin k → ℕ} {w : Fin n → Fin k} (hw : HasContent α w)
    (r : List (Fin (n-1))) : HasContent α (executeSwaps r w) := by
  rw [executeSwaps_eq]
  exact hw.reindex _

/-- Equal letters retain their relative order. -/
theorem leftmostSteps_stable {w : Fin n → Fin k} {i j : Fin n} (hij : i < j) (he : w i = w j) :
    (swapPermutation n (leftmostSteps w)).symm i <
    (swapPermutation n (leftmostSteps w)).symm j := by
  rw [swapPermutation_leftmostSteps, rowPermutation, Equiv.symm_symm, standardize_lt]
  exact .inr ⟨he, hij⟩

/-- The inverse permutation has the same ordinary inversion count. -/
theorem ordinaryInversions_symm (T : StandardWord n) :
    ordinaryInversions T.symm = ordinaryInversions T := by
  rw [ordinaryInversions_sum, ordinaryInversions_sum, Finset.sum_comm]
  symm
  apply Fintype.sum_equiv T
  intro j
  apply Fintype.sum_equiv T
  intro i
  simp only [Equiv.symm_apply_apply, and_comm]

/-- The row permutation accounts for the strict inversions of the input word. -/
theorem rowPermutation_inversions (w : Fin n → Fin k) :
    ordinaryInversions (rowPermutation w) = ordinaryInversions w := by
  rw [rowPermutation, ordinaryInversions_symm, standardize_ordinaryInversions]

/-- An exchange of positions in a permutation can remove at most one inversion. -/
theorem swapPositions_bound (T : StandardWord n) (i : Fin (n-1)) :
    ordinaryInversions T ≤ ordinaryInversions ((positionSwap i).trans T) + 1 := by
  rcases lt_or_gt_of_ne (T.injective.ne (smallLetter_lt i).ne) with h | h
  · have hg : ((positionSwap i).trans T) (largeLetter i) <
        ((positionSwap i).trans T) (smallLetter i) := by
      simpa only [Equiv.trans_apply, positionSwap, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using h
    have he : swapAdjacentPositions i ((positionSwap i).trans T) = ⇑T :=
      funext fun a => congrArg T (Equiv.swap_apply_self _ _ a)
    have ha := swapAdjacentPositions_inversions hg
    rw [he] at ha
    exact (Nat.le_succ _).trans (ha.le.trans (Nat.le_succ _))
  · exact (swapAdjacentPositions_inversions h).ge

/-- Every simple expression has at least the inversion length of its product. -/
theorem swapPermutation_bound (n : ℕ) (r : List (Fin (n-1))) :
    ordinaryInversions (swapPermutation n r) ≤ r.length := by
  rw [← ordinaryInversions_symm]
  induction r with
  | nil => exact (ordinaryInversions_eq_zero_iff.mpr (fun _ _ h => h)).le
  | cons i r ih =>
    rw [swapPermutation, List.length_cons]
    let T := (swapPermutation n r).symm
    have he : (positionSwap i).trans ((positionSwap i).trans T) = T :=
      Equiv.ext fun a => congrArg T (Equiv.swap_apply_self _ _ a)
    have hb := swapPositions_bound ((positionSwap i).trans T) i
    rw [he] at hb
    exact hb.trans (Nat.succ_le_succ ih)

/-- Minimality of the recorded expression among all expressions for that permutation. -/
theorem leftmostSteps_reduced (w : Fin n → Fin k) (r : List (Fin (n-1)))
    (h : swapPermutation n r = rowPermutation w) : (leftmostSteps w).length ≤ r.length := by
  rw [leftmostSteps_length, ← rowPermutation_inversions w, ← h]
  exact swapPermutation_bound n r

end LeanSF.QtKostka
