module

public import Papers.QtKostka.SortedWord

/-!
# Comparing two choices of the next position

Two distinct simple indices have either disjoint or overlapping pairs
of positions. We record the corresponding commutations and braid moves
on both words and any module with the stated generator relations.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {i j : Fin (n-1)}
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {t : R} {U : Fin (n-1) → Module.End R V}

/-- Disjoint consecutive pairs of positions. -/
def StepsApart (i j : Fin (n-1)) : Prop :=
  i.val + 1 < j.val ∨ j.val + 1 < i.val

/-- The two pairs have precisely one position in common. -/
def StepsOverlap (i j : Fin (n-1)) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Distinct indices exhaust these cases. -/
theorem steps_cases (h : i ≠ j) : StepsApart i j ∨ StepsOverlap i j := by
  unfold StepsApart StepsOverlap
  omega

/-- Disjointness is symmetric. -/
theorem StepsApart.symm (h : StepsApart i j) : StepsApart j i := Or.symm h

/-- Overlap is symmetric. -/
theorem StepsOverlap.symm (h : StepsOverlap i j) : StepsOverlap j i := Or.symm h

/-- The endpoints of disjoint pairs are all distinct across the two pairs. -/
theorem StepsApart.endpoints (h : StepsApart i j) :
    smallLetter i ≠ smallLetter j ∧ smallLetter i ≠ largeLetter j ∧
    largeLetter i ≠ smallLetter j ∧ largeLetter i ≠ largeLetter j := by
  unfold StepsApart at h
  simp only [Ne, Fin.ext_iff, smallLetter, largeLetter]
  omega

/-- A move at j leaves both entries at the distant pair i unchanged. -/
theorem StepsApart.entries (h : StepsApart i j) (w : ContentWords n α) :
    (wordStep j w).val (smallLetter i) = w.val (smallLetter i) ∧
      (wordStep j w).val (largeLetter i) = w.val (largeLetter i) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.endpoints
  simp only [wordStep, positionMove_apply, Equiv.swap_apply_of_ne_of_ne ha hb,
    Equiv.swap_apply_of_ne_of_ne hc hd, and_self]

/-- The distant square on content words. -/
theorem StepsApart.words (h : StepsApart i j) (w : ContentWords n α) :
    wordStep i (wordStep j w) = wordStep j (wordStep i w) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.endpoints
  exact positionMove_commute ha hb hc hd _

/-- The corresponding commuting square in an arbitrary representation. -/
theorem StepsApart.operators (h : StepsApart i j) (hu : TypeAHecke.Relations n t U) (v : V) :
    U i (U j v) = U j (U i v) := by
  have he : U i * U j = U j * U i :=
    h.elim (hu.2.2 i j) fun hh => (hu.2.2 j i hh).symm
  exact DFunLike.congr_fun he v

/-- Braid on the left and right consecutive pairs of a triple. -/
theorem wordStep_braid_left (h : i.val + 1 = j.val) (w : ContentWords n α) :
    wordStep i (wordStep j (wordStep i w)) = wordStep j (wordStep i (wordStep j w)) := by
  have he : largeLetter i = smallLetter j := Fin.ext h
  have hl := smallLetter_lt i
  rw [he] at hl
  have hr := smallLetter_lt j
  unfold wordStep
  rw [he]
  exact positionMove_braid hl.ne hr.ne (hl.trans hr).ne w

/-- The two terminal words of the three-step exchanges coincide. -/
theorem StepsOverlap.words (h : StepsOverlap i j) (w : ContentWords n α) :
    wordStep i (wordStep j (wordStep i w)) = wordStep j (wordStep i (wordStep j w)) :=
  h.elim (fun h' => wordStep_braid_left h' w) fun h' => (wordStep_braid_left h' w).symm

/-- Braid on any representation with the Hecke relations. -/
theorem StepsOverlap.operators (h : StepsOverlap i j) (hu : TypeAHecke.Relations n t U) (v : V) :
    U i (U j (U i v)) = U j (U i (U j v)) := by
  have he : U i * U j * U i = U j * U i * U j :=
    h.elim (hu.2.1 i j) fun hh => (hu.2.1 j i hh).symm
  exact DFunLike.congr_fun he v

end LeanSF.QtKostka
