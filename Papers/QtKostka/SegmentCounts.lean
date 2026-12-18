module

public import Papers.QtKostka.SegmentPrefix

/-!
# Counting the entries already read in a segment

For a fixed position j, look at the prefix ending just before its entry.
At the segment of e its multiplicity is at most the depth of e if e has
not been read yet and strictly larger if e has been read. At a cut there
are no later cells in that segment.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {T : StandardWord n} {D : Finset (Fin n)}
  {e j k : Fin n}

/-- The actual prefix counts before position T_j in the word of T. -/
noncomputable def countsAt (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) : Fin n → ℕ :=
  prefixContent (fillingWord μ T) (T j).val

/-- Membership in the prefix in terms of entries and segments. -/
theorem countsAt_card (μ : Nat.Partition n) (T : StandardWord n) (j k : Fin n) :
    countsAt μ T j k =
      (Finset.univ.filter fun q => segmentTop μ (descents μ T) q = k ∧ T q < T j).card :=
  segmentWord_prefix _ _ _ _ _

/-- Counts before reading e recover its exact depth. -/
theorem countsAt_self (μ : Nat.Partition n) (T : StandardWord n) (e : Fin n) :
    countsAt μ T e (segmentTop μ (descents μ T) e) = segmentDepth μ (descents μ T) e :=
  segmentWord_multiplicity (Finset.Subset.refl _) e

/-- A cell that has not yet been read bounds the prefix within its segment. -/
theorem countsAt_le_depth (h : T j ≤ T e) (μ : Nat.Partition n) :
    countsAt μ T j (segmentTop μ (descents μ T) e) ≤ segmentDepth μ (descents μ T) e := by
  rw [← countsAt_self μ T, countsAt_card, countsAt_card]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hm, he, hl⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hm, he, hl.trans_le h⟩

/-- Once e has been read the count is strictly larger than its depth. -/
theorem depth_lt_countsAt (h : T e < T j) (μ : Nat.Partition n) :
    segmentDepth μ (descents μ T) e < countsAt μ T j (segmentTop μ (descents μ T) e) := by
  rw [← countsAt_self μ T, countsAt_card, countsAt_card]
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨hm, he, hl⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hm, he, hl.trans h⟩
  · intro hle
    have := hle (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2.2

/-- A cut below e rules out later positions with the same top. -/
theorem le_of_segment_cut (he : e ∈ D) (hk : segmentTop μ D k = segmentTop μ D e) :
    k ≤ e := by
  apply le_of_not_gt
  intro h
  have hs := (segmentTop_eq_iff h.le).mp hk.symm
  exact hs.2.2 _ rfl le_rfl h he

/-- Reading the last cell of a segment exhausts the segment. -/
theorem countsAt_after_cut (he : e ∈ descents μ T) (h : T e < T j) :
    countsAt μ T j (segmentTop μ (descents μ T) e) = segmentDepth μ (descents μ T) e + 1 := by
  have hu : (Finset.univ.filter fun q =>
      segmentTop μ (descents μ T) q = segmentTop μ (descents μ T) e ∧ T q < T j) =
      insert e (segmentPrior μ (descents μ T) e) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, mem_segmentPrior, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq, _⟩
      exact (le_of_segment_cut he hq).eq_or_lt.imp_right (fun hl => ⟨hq, hl⟩)
    · rintro (rfl | ⟨hq, hl⟩)
      · exact ⟨rfl, h⟩
      · exact ⟨hq, (segment_entry_strict (Finset.Subset.refl _) hq hl).trans h⟩
  rw [countsAt_card, hu, segmentDepth, Finset.card_insert_of_notMem]
  exact fun hm => lt_irrefl _ (mem_segmentPrior.mp hm).2

/-- Each potential count not exceeding the depth of e is realized at a unique
height along the uncut interval ending at e. -/
theorem exists_segment_depth (μ : Nat.Partition n) (D : Finset (Fin n)) (e : Fin n) :
    ∀ c ≤ segmentDepth μ D e, ∃ q, q ≤ e ∧ segmentTop μ D q = segmentTop μ D e ∧
      segmentDepth μ D q = c := by
  apply segment_induction μ D _ _ e
  · intro k hk c hc
    rw [segmentDepth_top hk] at hc
    exact ⟨k, le_rfl, rfl, (segmentDepth_top hk).trans (Nat.eq_zero_of_le_zero hc).symm⟩
  · intro k hd hn ih c hc
    rcases hc.eq_or_lt with h | h
    · exact ⟨_, le_rfl, rfl, h.symm⟩
    · rw [segmentDepth_lower hd hn] at h
      obtain ⟨q, hq, he, hdepth⟩ := ih c (Nat.le_of_lt_succ h)
      exact ⟨q, hq.trans (lt_lower hd).le, he.trans ((top_lower_eq_iff hd).mpr hn), hdepth⟩

end LeanSF.QtKostka
