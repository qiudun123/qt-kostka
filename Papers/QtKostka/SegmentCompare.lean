module

public import Papers.QtKostka.SegmentKeys

/-!
# Relating smaller keys to degree pairs

In a fixed column segment only the last cell e before j can contribute to
the count. When the comparison is inside the attack interval, its entry
must exceed that of j. Outside the interval the edge after e must be a cut.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {T : StandardWord n} {e f j k : Fin n}

/-- When a degree pair has already been read at its first position the
corresponding descent is genuine, and the lower neighbor strictly precedes j. -/
theorem degreePair_read (hp : (e, j) ∈ degreePairs μ T) (h : T e < T j) :
    e ∈ descents μ T ∧ lower μ e < j := by
  obtain ⟨_, hc⟩ := mem_degreePairs.mp hp
  change T (comparisonIndex μ e j) < T e at hc
  rcases lt_or_ge j.val (cutoff μ e) with hl | hl
  · rw [comparisonIndex_before hl] at hc
    exact (hc.not_ge h.le).elim
  obtain ⟨hd, hcmp⟩ := comparisonIndex_after hl
  rw [hcmp] at hc
  rw [cutoff, ite_eq_left hd] at hl
  exact ⟨Finset.mem_filter.mpr ⟨hd, hc⟩, (show lower μ e ≤ j from hl).lt_of_ne
    (fun he => (hc.trans h).ne (congrArg T he))⟩

/-- Every degree pair gives an exact earlier cell matching both the first key
component and the specialized exponent in that segment. -/
theorem degreePair_matchesNext (hp : (e, j) ∈ degreePairs μ T) :
    ∃ q < j, MatchesNext μ T j (segmentTop μ (descents μ T) e) q := by
  rcases lt_or_ge (T e) (T j) with he | he
  · obtain ⟨hd, hl⟩ := degreePair_read hp he
    exact ⟨_, hl, matchesNext_cut hd he⟩
  · obtain ⟨q, hq, hm⟩ := matchesNext_unread μ he
    exact ⟨q, hq.trans_lt (mem_degreePairs.mp hp).1, hm⟩

/-- The letter of the earlier endpoint belongs to S at the later endpoint. -/
theorem degreePair_smallerAt (hp : (e, j) ∈ degreePairs μ T) :
    segmentTop μ (descents μ T) e ∈ smallerAt μ T j := by
  obtain ⟨q, hq, he, _⟩ := degreePair_matchesNext hp
  exact mem_smallerAt.mpr (.inl (he.trans_lt (Int.ofNat_lt.mpr (rectangleNumber_strict μ hq))))

/-- There cannot be a strictly later cell of the same segment still preceding j. -/
theorem degreePair_last (hp : (e, j) ∈ degreePairs μ T)
    (hf : segmentTop μ (descents μ T) f = segmentTop μ (descents μ T) e)
    (hl : f < j) : f ≤ e := by
  apply le_of_not_gt
  intro h
  have hs := (segmentTop_eq_iff h.le).mp hf.symm
  have hd := domain_of_col h hs.2.1
  have hc : cutoff μ e ≤ j.val := by
    rw [cutoff, ite_eq_left hd]
    exact ((lower_le_of_col h hs.2.1).trans hl.le)
  have he : T (comparisonIndex μ e j) < T e := (mem_degreePairs.mp hp).2
  rw [(comparisonIndex_after hc).2] at he
  exact hs.2.2 e rfl le_rfl h (Finset.mem_filter.mpr ⟨hd, he⟩)

/-- Each segment contributes at most one degree pair ending at j. -/
theorem degreePair_unique (hp : (e, j) ∈ degreePairs μ T) (hp' : (f, j) ∈ degreePairs μ T)
    (h : segmentTop μ (descents μ T) e = segmentTop μ (descents μ T) f) : e = f :=
  le_antisymm (degreePair_last hp' h (mem_degreePairs.mp hp).1)
    (degreePair_last hp h.symm (mem_degreePairs.mp hp').1)

/-- Conversely, take the last cell of a smaller-key segment strictly before j.
Inside the attack interval the comparison is forced by the first key component. -/
theorem degreePair_of_last
    (hnum : nextNumber μ T j (segmentTop μ (descents μ T) e) ≤ rectangleNumber μ j)
    (hne : segmentTop μ (descents μ T) e ≠ segmentTop μ (descents μ T) j)
    (he : e < j)
    (hl : ∀ f, segmentTop μ (descents μ T) f = segmentTop μ (descents μ T) e → f < j → f ≤ e) :
    (e, j) ∈ degreePairs μ T := by
  apply mem_degreePairs.mpr
  refine ⟨he, ?_⟩
  change T (comparisonIndex μ e j) < T e
  rcases lt_or_ge j.val (cutoff μ e) with hc | hc
  · rw [comparisonIndex_before hc]
    rcases (T.injective.ne he.ne).lt_or_gt with ht | ht
    · have hn := nextNumber_after μ ht
      have hu := Int.ofNat_lt.mpr ((rectangleNumber_lt_next_iff μ e j).mpr hc)
      exact ((hu.trans_le hn).not_ge hnum).elim
    · exact ht
  · obtain ⟨hd, hcmp⟩ := comparisonIndex_after hc
    rw [hcmp]
    rw [cutoff, ite_eq_left hd] at hc
    have hle : lower μ e ≤ j := hc
    by_contra hn
    have hn' : e ∉ descents μ T := fun hd' => hn (Finset.mem_filter.mp hd').2
    have ht := (top_lower_eq_iff hd).mpr hn'
    rcases hle.eq_or_lt with hq | hq
    · exact hne (ht.trans (congrArg _ hq))
    · exact (lt_lower hd).not_ge (hl _ ht.symm hq)

/-- Every smaller letter is the top of a unique contributing segment. -/
theorem degreePair_of_nextNumber_le (hnum : nextNumber μ T j k ≤ rectangleNumber μ j)
    (hne : k ≠ segmentTop μ (descents μ T) j) :
    ∃ e, (e, j) ∈ degreePairs μ T ∧ segmentTop μ (descents μ T) e = k := by
  obtain ⟨ht, hk⟩ := top_of_nextNumber_le hnum hne
  let s := Finset.univ.filter fun f => segmentTop μ (descents μ T) f = k ∧ f < j
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hk⟩⟩
  let e := s.max' hs
  have he : e ∈ s := Finset.max'_mem _ _
  obtain ⟨heq, hl⟩ := (Finset.mem_filter.mp he).2
  refine ⟨e, degreePair_of_last (heq.symm ▸ hnum) (heq.symm ▸ hne) hl ?_, heq⟩
  exact fun f hf hj => Finset.le_max' _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hf.trans heq, hj⟩)

/-- The only letter with first key component equal to h_j is the letter of j. -/
theorem nextNumber_eq_iff :
    nextNumber μ T j k = rectangleNumber μ j ↔ k = segmentTop μ (descents μ T) j := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨e, he, rfl⟩ := degreePair_of_nextNumber_le h.le hn
    obtain ⟨q, hq, hm⟩ := degreePair_matchesNext he
    exact (Int.ofNat_lt.mpr (rectangleNumber_strict μ hq)).ne (hm.1.symm.trans h)
  · rintro rfl
    exact (matchesNext_depth (countsAt_self μ T j)).1

/-- Each letter of S arises from a degree pair. -/
theorem smallerAt_degreePair (h : k ∈ smallerAt μ T j) :
    ∃ e, (e, j) ∈ degreePairs μ T ∧ segmentTop μ (descents μ T) e = k :=
  degreePair_of_nextNumber_le (nextNumber_le_of_mem h) (smallerAt_ne h)

/-- Hence no tie-break is needed at a smaller key. -/
theorem smallerAt_iff_number :
    k ∈ smallerAt μ T j ↔ nextNumber μ T j k < rectangleNumber μ j := by
  refine ⟨fun h => ?_, fun h => mem_smallerAt.mpr (.inl h)⟩
  obtain ⟨e, he, rfl⟩ := smallerAt_degreePair h
  obtain ⟨q, hq, hm⟩ := degreePair_matchesNext he
  exact hm.1.trans_lt (Int.ofNat_lt.mpr (rectangleNumber_strict μ hq))

end LeanSF.QtKostka
