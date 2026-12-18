module

public import Papers.QtKostka.AdjacentSort

/-!
# The leftmost adjacent inversion algorithm

The fuel is the exact ordinary inversion count. The recursive equations
below have no fuel argument and require no assumption on the length of
the word or the number of repeated letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {w : Fin n → Fin k} {i : Fin (n-1)}

/-- All currently available adjacent strict inversions. -/
def adjacentFalls (w : Fin n → Fin k) : Finset (Fin (n-1)) :=
  Finset.univ.filter fun i => w (largeLetter i) < w (smallLetter i)

/-- Which exchanges are allowed in the sorting step. -/
theorem mem_adjacentFalls :
    i ∈ adjacentFalls w ↔ w (largeLetter i) < w (smallLetter i) := by
  simp [adjacentFalls]

/-- A strict inversion exists if and only if an exchange is possible. -/
theorem adjacentFalls_nonempty :
    (adjacentFalls w).Nonempty ↔ 0 < ordinaryInversions w := by
  rw [ordinaryInversions_eq_order, Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(_, _), mem_orderInversions.mpr ⟨smallLetter_lt j, mem_adjacentFalls.mp hj⟩⟩
  · intro h
    obtain ⟨a, b, hk, he⟩ := exists_neighbor_inversion Function.injective_id h
    obtain ⟨j, ha, hb⟩ := simple_of_neighbors (T := Equiv.refl _) hk
    change a = smallLetter j at ha
    change b = largeLetter j at hb
    rw [ha, hb] at he
    exact ⟨j, mem_adjacentFalls.mpr (mem_orderInversions.mp he).2⟩

/-- The stopping condition characterizes weakly increasing words. -/
theorem ordinaryInversions_eq_zero_iff :
    ordinaryInversions w = 0 ↔ Monotone w := by
  rw [ordinaryInversions_eq_order, Finset.card_eq_zero]
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with rfl | hl
    · exact le_rfl
    · by_contra! hw
      have he : (i,j) ∈ orderInversions id w := mem_orderInversions.mpr ⟨hl, hw⟩
      rw [h] at he
      exact Finset.notMem_empty _ he
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ he
    obtain ⟨hij, hw⟩ := mem_orderInversions.mp he
    exact hw.not_ge (h hij.le)

/-- The stable ranks at termination are precisely the original indices. -/
theorem standardize_of_monotone (h : Monotone w) : standardize w = Equiv.refl _ := by
  apply standardWord_ext
  intro i j
  rw [standardize_lt]
  constructor
  · rintro (hl | ⟨_, hl⟩)
    · exact lt_of_not_ge fun he => hl.not_ge (h he)
    · exact hl
  · intro hl
    exact (h hl.le).lt_or_eq.imp_right fun he => ⟨he, hl⟩

/-- The index recorded in the next step when an exchange is possible. -/
def nextFall (h : (adjacentFalls w).Nonempty) : Fin (n-1) :=
  (adjacentFalls w).min' h

/-- The chosen pair is inverted and every earlier adjacent pair is in order. -/
theorem nextFall_spec (h : (adjacentFalls w).Nonempty) :
    w (largeLetter (nextFall h)) < w (smallLetter (nextFall h)) ∧
      ∀ j, j < nextFall h → w (smallLetter j) ≤ w (largeLetter j) := by
  refine ⟨mem_adjacentFalls.mp (Finset.min'_mem _ h), fun j hj => le_of_not_gt fun he => ?_⟩
  exact hj.not_ge (Finset.min'_le _ _ (mem_adjacentFalls.mpr he))

/-- Record the successive leftmost exchanges, up to the given number of steps. -/
def leftmostStepsAux : ℕ → (Fin n → Fin k) → List (Fin (n-1))
  | 0, _ => []
  | m+1, w => if h : (adjacentFalls w).Nonempty then
      nextFall h :: leftmostStepsAux m (swapAdjacentPositions (nextFall h) w)
    else []

/-- The actual list of exchanges in Step 2. -/
def leftmostSteps (w : Fin n → Fin k) : List (Fin (n-1)) :=
  leftmostStepsAux (ordinaryInversions w) w

/-- The list is empty at termination. -/
theorem leftmostSteps_done (h : Monotone w) : leftmostSteps w = [] := by
  rw [leftmostSteps, ordinaryInversions_eq_zero_iff.mpr h, leftmostStepsAux]

/-- Each nonterminal step records the least index and continues on the interchanged word. -/
theorem leftmostSteps_next (h : (adjacentFalls w).Nonempty) :
    leftmostSteps w = nextFall h :: leftmostSteps (swapAdjacentPositions (nextFall h) w) := by
  rw [leftmostSteps, ← swapAdjacentPositions_inversions (nextFall_spec h).1,
    leftmostStepsAux, dite_eq_left h]
  rfl

/-- Induction on the precise sequence of recorded exchanges. -/
theorem leftmost_induction {P : (Fin n → Fin k) → Prop}
    (done : ∀ v, Monotone v → P v)
    (next : ∀ v (h : (adjacentFalls v).Nonempty),
      P (swapAdjacentPositions (nextFall h) v) → P v) (w : Fin n → Fin k) : P w := by
  generalize he : ordinaryInversions w = m
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hv : (adjacentFalls w).Nonempty
    · apply next w hv
      exact ih _ ((Nat.lt_succ_self _).trans_eq
        ((swapAdjacentPositions_inversions (nextFall_spec hv).1).trans he)) _ rfl
    · rw [adjacentFalls_nonempty, not_lt, Nat.le_zero, ordinaryInversions_eq_zero_iff] at hv
      exact done _ hv

/-- The algorithm uses exactly as many exchanges as the original word has inversions. -/
theorem leftmostSteps_length (w : Fin n → Fin k) :
    (leftmostSteps w).length = ordinaryInversions w := by
  induction w using leftmost_induction with
  | done v h => rw [leftmostSteps_done h, List.length_nil, ordinaryInversions_eq_zero_iff.mpr h]
  | next v h ih =>
    rw [leftmostSteps_next h, List.length_cons, ih, swapAdjacentPositions_inversions (nextFall_spec h).1]

end LeanSF.QtKostka
