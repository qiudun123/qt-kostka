module

public import Papers.QtKostka.WordAction
public import Papers.QtKostka.SortingElement

/-!
# The cyclic vector of the word module

The weakly increasing word is constructed from the actual block labels.
Its basis vector is fixed on all internal generators. Reading the
recorded exchanges backwards generates any prescribed basis vector.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]

/-- The word with all copies of each letter in its original block. -/
noncomputable def sortedContent (hα : IsWeakComposition n α) : ContentWords n α :=
  ⟨underlyingWord hα (Equiv.refl _), underlyingWord_content hα _⟩

/-- Each letter of the sorted word is just the block containing its position. -/
theorem sortedContent_at (hα : IsWeakComposition n α) {i : Fin n} {a : Fin k}
    (hi : i ∈ labelBlock n α a) : (sortedContent hα).val i = a :=
  labelBlock_unique (refinement_iff_mem.mp (underlyingWord_refines hα (Equiv.refl _)) i) hi

/-- The sorted word is weakly increasing. -/
theorem sortedContent_monotone (hα : IsWeakComposition n α) : Monotone (sortedContent hα).val := by
  intro i j hij
  by_contra! he
  exact hij.not_gt ((underlyingWord_refines hα (Equiv.refl _)).lt he)

/-- The identity ranks force the sorted word uniquely. -/
theorem eq_sortedContent (w : ContentWords n α) (hw : Monotone w.val) :
    w = sortedContent w.property.total := by
  have he := (standardize_refines w.property).underlying_eq w.property.total
  rw [standardize_of_monotone hw] at he
  exact Subtype.ext he.symm

/-- Agreement with the initial partition word in Theorem 5.4. -/
theorem sortedContent_initial (lam : Nat.Partition n) :
    (sortedContent (rows_total lam)).val = initialWord lam :=
  (initialWord_refinement lam).underlying_eq (rows_total lam)

/-- The adjacent positions of the sorted word agree exactly at internal indices. -/
theorem sortedContent_equal (hα : IsWeakComposition n α) (i : Fin (n-1)) :
    (sortedContent hα).val (smallLetter i) = (sortedContent hα).val (largeLetter i) ↔
      Internal α i := by
  have hr : IsRefinement α (sortedContent hα).val (Equiv.refl _) :=
    underlyingWord_refines hα _
  constructor
  · intro he
    refine ⟨_,refinement_iff_mem.mp hr (smallLetter i),?_⟩
    rw [he]
    exact refinement_iff_mem.mp hr _
  · rintro ⟨a,ha,hb⟩
    rw [sortedContent_at hα ha, sortedContent_at hα hb]

/-- The invariant vector v of the initial word. -/
noncomputable def sortedVector (R : Type*) [CommRing R] (hα : IsWeakComposition n α) :
    WordModule R n α :=
  wordBasis R n α (sortedContent hα)

/-- In the indicated word module, this vector satisfies the trivial parabolic relations. -/
theorem sortedVector_fixed (t : R) (hα : IsWeakComposition n α) :
    BlockFixed α t (wordGenerator α t) (sortedVector R hα) := by
  intro i hi
  exact wordGenerator_equal t ((sortedContent_equal hα i).mpr hi)

/-- Induct on the number of strict inversions of a fixed-content word. -/
theorem contentWord_induction {P : ContentWords n α → Prop}
    (done : ∀ hα : IsWeakComposition n α, P (sortedContent hα))
    (next : ∀ (w : ContentWords n α) (h : (adjacentFalls w.val).Nonempty),
      P (wordStep (nextFall h) w) → P w) (w : ContentWords n α) : P w := by
  generalize he : ordinaryInversions w.val = m
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases hv : (adjacentFalls w.val).Nonempty
    · apply next w hv
      exact ih _ ((Nat.lt_succ_self _).trans_eq
        ((wordStep_fall (w := w) (nextFall_spec hv).1).trans he)) _ rfl
    · rw [adjacentFalls_nonempty, not_lt, Nat.le_zero, ordinaryInversions_eq_zero_iff] at hv
      exact (eq_sortedContent w hv).symm ▸ done _

/-- Applying the chronological product of simple factors to the sorted vector gives v_w. -/
theorem wordBasis_from_sorted (t : R) (w : ContentWords n α) :
    oppositeProduct (wordGenerator α t) (leftmostSteps w.val) (sortedVector R w.property.total) =
      wordBasis R n α w := by
  induction w using contentWord_induction with
  | done hα =>
    rw [leftmostSteps_done (sortedContent_monotone hα), oppositeProduct]
    rfl
  | next w h ih =>
    have ha : (wordStep (nextFall h) w).val (smallLetter (nextFall h)) <
        (wordStep (nextFall h) w).val (largeLetter (nextFall h)) := by
      rw [wordStep_small, wordStep_large]
      exact (nextFall_spec h).1
    rw [leftmostSteps_next h, oppositeProduct, Module.End.mul_apply, ← wordStep_val,
      ih, wordGenerator_rise t ha, wordStep_twice]

end LeanSF.QtKostka
