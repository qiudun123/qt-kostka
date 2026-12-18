module

public import Papers.QtKostka.NextOccurrence

/-!
# Three positions of the last cell before the current one

When a different run reaches before j, its last such cell e either
attacks j, has its lower neighbor before j, or sits directly over j.
Treat the boundary between the last two cases explicitly.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {T : StandardWord n} {e f j k q : Fin n}

/-- If a whole segment follows j, its next key has larger first coordinate. -/
theorem nextNumber_later (h : j < k) (μ : Nat.Partition n) (T : StandardWord n) :
    (rectangleNumber μ j : ℤ) < nextNumber μ T j k :=
  ((Int.ofNat_lt.mpr (rectangleNumber_strict μ h)).trans_le (segmentOffsets_ge μ _ k)).trans_le
    (le_add_of_nonneg_right (by positivity))

/-- Case (1), including the converse identification of the segment.
An attack cannot be in the column of j, and there is no intermediate
member of the segment. Its top contributes exactly for an inversion. -/
theorem nextNumber_inside (he : e < j) (hc : j.val < cutoff μ e) (T : StandardWord n) :
    colAt μ e ≠ colAt μ j ∧
    (∀ f, segmentTop μ (descents μ T) f = segmentTop μ (descents μ T) e → f < j → f ≤ e) ∧
    (segmentTop μ (descents μ T) e ∈ smallerAt μ T j ↔ T j < T e) := by
  have haux (f : Fin n) (hf : e < f) (heq : colAt μ e = colAt μ f) (h : f ≤ j) : False := by
    rw [cutoff, ite_eq_left (domain_of_col hf heq)] at hc
    exact hc.not_ge ((lower_le_of_col hf heq).trans h)
  refine ⟨fun h => haux j he h le_rfl,
    fun f hf hl => le_of_not_gt fun ht => haux f ht (same_segment_col hf.symm) hl.le, ?_⟩
  constructor
  · intro hm
    rcases (T.injective.ne he.ne).lt_or_gt with hl | hl
    · have hu := Int.ofNat_lt.mpr ((rectangleNumber_lt_next_iff μ e j).mpr hc)
      exact ((hu.trans_le (nextNumber_after μ hl)).not_ge (nextNumber_le_of_mem hm)).elim
    exact hl
  · intro h
    apply degreePair_smallerAt
    apply mem_degreePairs.mpr
    refine ⟨he, ?_⟩
    change T (comparisonIndex μ e j) < T e
    rwa [comparisonIndex_before hc]

/-- Cases (2) and (3). The cut is forced when the lower neighbor is
at or before j and the two segments differ. -/
theorem nextNumber_cut (hc : cutoff μ e ≤ j.val)
    (hne : segmentTop μ (descents μ T) e ≠ segmentTop μ (descents μ T) j)
    (hl : ∀ f, segmentTop μ (descents μ T) f = segmentTop μ (descents μ T) e → f < j → f ≤ e) :
    e ∈ descents μ T := by
  by_contra hn
  have hd := (comparisonIndex_after hc).1
  have ht := (top_lower_eq_iff hd).mpr hn
  rw [cutoff, ite_eq_left hd] at hc
  rcases (show lower μ e ≤ j from hc).eq_or_lt with h | h
  · exact hne (ht.trans (congrArg _ h))
  exact (lt_lower hd).not_ge (hl _ ht.symm h)

/-- For every such cut the whole segment precedes j. Its next position
is either at or above e, or is the actual box just below the cut.
In the equality case only the first possibility can occur. -/
theorem nextNumber_outside (he : e ∈ descents μ T) (hc : cutoff μ e ≤ j.val) :
    (∀ f, segmentTop μ (descents μ T) f = segmentTop μ (descents μ T) e → f < j) ∧
    segmentTop μ (descents μ T) e ∈ smallerAt μ T j ∧
    (cutoff μ e = j.val → T j < T e) ∧
    (T j < T e →
      ∃ q ≤ e, MatchesNext μ T j (segmentTop μ (descents μ T) e) q) ∧
    (T e < T j → lower μ e < j ∧
      MatchesNext μ T j (segmentTop μ (descents μ T) e) (lower μ e)) := by
  have hij : e < j := (lt_cutoff μ e).trans_le hc
  have hp : (e,j) ∈ degreePairs μ T := by
    apply mem_degreePairs.mpr
    refine ⟨hij, ?_⟩
    change T (comparisonIndex μ e j) < T e
    rw [(comparisonIndex_after hc).2]
    exact (Finset.mem_filter.mp he).2
  refine ⟨fun _ hf => (le_of_segment_cut he hf).trans_lt hij, degreePair_smallerAt hp,
    ?_, fun h => matchesNext_unread μ h.le, fun h => ⟨(degreePair_read hp h).2,
      matchesNext_cut he h⟩⟩
  intro h
  rw [cutoff, ite_eq_left (Finset.mem_filter.mp he).1] at h
  rw [← (Fin.ext h : lower μ e = j)]
  exact (Finset.mem_filter.mp he).2

end LeanSF.QtKostka
