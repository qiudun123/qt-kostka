module

public import Papers.QtKostka.WordOverlap

/-!
# Transport from a cyclic vector by descents

Define the vector at a word by the recorded leftmost sort. The two
relations for distant and neighboring pairs imply the same recursion
for any strict descent. The proof is by the ordinary inversion count of
the actual word, allowing repetitions and zero parts in the content.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {t : R} {U : Fin (n-1) → Module.End R V} {i : Fin (n-1)} {w : ContentWords n α}

/-- Apply the product associated with the stable row permutation to v. -/
noncomputable def wordTransport (U : Fin (n-1) → Module.End R V) (v : V) (w : ContentWords n α) : V :=
  oppositeProduct U (leftmostSteps w.val) v

/-- At the sorted word the product is empty. -/
theorem wordTransport_sorted (U : Fin (n-1) → Module.End R V) (v : V)
    (hα : IsWeakComposition n α) : wordTransport U v (sortedContent hα) = v := by
  rw [wordTransport, leftmostSteps_done (sortedContent_monotone _), oppositeProduct]
  rfl

/-- The recursion along the prescribed leftmost sort. -/
theorem wordTransport_first (U : Fin (n-1) → Module.End R V) (v : V)
    (h : (adjacentFalls w.val).Nonempty) :
    wordTransport U v w = U (nextFall h) (wordTransport U v (wordStep (nextFall h) w)) := by
  rw [wordTransport, leftmostSteps_next h, oppositeProduct]
  rfl

/-- A distant pair at which an inversion occurs remains inverted. -/
theorem StepsApart.fall {j : Fin (n-1)} (h : StepsApart i j)
    (hi : w.val (largeLetter i) < w.val (smallLetter i)) :
    (wordStep j w).val (largeLetter i) < (wordStep j w).val (smallLetter i) := by
  rw [(h.entries w).1, (h.entries w).2]
  exact hi

/-- Any descent can serve as the first exchange without altering the transported vector. -/
theorem wordTransport_fall (hu : TypeAHecke.Relations n t U) (v : V)
    (hi : w.val (largeLetter i) < w.val (smallLetter i)) :
    wordTransport U v w = U i (wordTransport U v (wordStep i w)) := by
  suffices aux : ∀ m, ∀ w : ContentWords n α, ordinaryInversions w.val = m →
      ∀ i, w.val (largeLetter i) < w.val (smallLetter i) →
        wordTransport U v w = U i (wordTransport U v (wordStep i w)) from aux _ w rfl i hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx a ha
    have lower (y : ContentWords n α) (hy : ordinaryInversions y.val < ordinaryInversions x.val) :=
      ih _ (hy.trans_eq hx) y rfl
    have hn : (adjacentFalls x.val).Nonempty := ⟨a,mem_adjacentFalls.mpr ha⟩
    let b := nextFall hn
    have hb : x.val (largeLetter b) < x.val (smallLetter b) := (nextFall_spec hn).1
    have hs : wordTransport U v x = U b (wordTransport U v (wordStep b x)) :=
      wordTransport_first U v hn
    by_cases he : a = b
    · rw [he, hs]
    have hla := wordStep_less ha
    have hlb := wordStep_less hb
    rcases steps_cases he with hd | hd
    · rw [hs, lower _ hlb a (hd.fall ha), lower _ hla b (hd.symm.fall hb),
        hd.words x, hd.operators hu]
    · have hx' := hd.next_fall ha.le hb
      have hy' := hd.symm.next_fall hb.le ha
      have hx'' := hd.last_fall ha
      have hy'' := hd.symm.last_fall hb
      rw [hs, lower _ hlb a hx', lower _ hla b hy',
        lower _ ((wordStep_less hx').trans hlb) b hx'',
        lower _ ((wordStep_less hy').trans hla) a hy'',
        hd.words x, hd.operators hu]

/-- At a strict ascent the transported vectors change by applying just the generator. -/
theorem wordTransport_rise (hu : TypeAHecke.Relations n t U) (v : V)
    (hi : w.val (smallLetter i) < w.val (largeLetter i)) :
    wordTransport U v (wordStep i w) = U i (wordTransport U v w) := by
  have h : (wordStep i w).val (largeLetter i) < (wordStep i w).val (smallLetter i) := by
    rw [wordStep_large, wordStep_small]
    exact hi
  rw [wordTransport_fall hu v h, wordStep_twice]

end LeanSF.QtKostka
