module

public import Papers.QtKostka.SegmentCounts

/-!
# Next keys for the word of a filling

For each position j the first coordinates of possible next keys are
compared with h_j. A degree pair ending in j gives a strictly earlier
rectangle position, whose label will also give the specialized next value.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {T : StandardWord n} {e j k q : Fin n}

/-- First coordinate of the next key of k before reading T_j. -/
noncomputable def nextNumber (μ : Nat.Partition n) (T : StandardWord n) (j k : Fin n) : ℤ :=
  segmentOffsets μ (descents μ T) k + (countsAt μ T j k : ℤ) * width μ

/-- The set S at the occurrence belonging to cell j. -/
noncomputable def smallerAt (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    Finset (Fin n) :=
  smallerKeys (width μ) (segmentOffsets μ (descents μ T)) (countsAt μ T j)
    (segmentTop μ (descents μ T) j)

/-- The actual key compared at T_j has first coordinate h_j. -/
theorem mem_smallerAt :
    k ∈ smallerAt μ T j ↔ nextNumber μ T j k < rectangleNumber μ j ∨
      (nextNumber μ T j k = rectangleNumber μ j ∧ k < segmentTop μ (descents μ T) j) := by
  have h := fillingWord_key μ T j
  rw [wordKey, fillingWord, segmentWord_apply] at h
  rw [smallerAt, mem_smallerKeys, nextKey, nextKey, countsAt, fillingWord, h,
    occurrenceHeight, Prod.Lex.toLex_lt_toLex]
  rfl

/-- A strict initial segment of keys omits the current letter. -/
theorem smallerAt_ne (h : k ∈ smallerAt μ T j) : k ≠ segmentTop μ (descents μ T) j :=
  fun e => (mem_smallerKeys.mp h).ne (congrArg _ e)

/-- An unused letter is too high and an index in S must be a top strictly before j. -/
theorem top_of_nextNumber_le (hle : nextNumber μ T j k ≤ rectangleNumber μ j)
    (hne : k ≠ segmentTop μ (descents μ T) j) :
    segmentTop μ (descents μ T) k = k ∧ k < j := by
  have h0 : 0 ≤ (countsAt μ T j k : ℤ) * width μ :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hw := colAt_lt_width μ j
  have hb := (rectangleNumber_bounds μ j).2
  unfold nextNumber segmentOffsets at hle
  split at hle
  · rename_i hk
    have hkj : k ≤ j := (rectangleNumber_strict μ).le_iff_le.mp (by omega)
    refine ⟨hk, hkj.lt_of_ne ?_⟩
    exact fun e => hne (e ▸ hk.symm)
  · omega

/-- Bounding the first coordinate of any smaller key. -/
theorem nextNumber_le_of_mem (h : k ∈ smallerAt μ T j) :
    nextNumber μ T j k ≤ rectangleNumber μ j :=
  (mem_smallerAt.mp h).elim (fun hl => hl.le) (fun he => he.1.le)

/-- The smaller-key letters are genuine tops strictly before j. -/
theorem smallerAt_top (h : k ∈ smallerAt μ T j) :
    segmentTop μ (descents μ T) k = k ∧ k < j :=
  top_of_nextNumber_le (nextNumber_le_of_mem h) (smallerAt_ne h)

/-- Position and exponent of a next value agree simultaneously with a specified cell. -/
def MatchesNext (μ : Nat.Partition n) (T : StandardWord n) (j k q : Fin n) : Prop :=
  nextNumber μ T j k = rectangleNumber μ q ∧
    boxLabel (reading μ k) + countsAt μ T j k = boxLabel (reading μ q)

/-- If the prefix count is the depth of q, then the next value is the one at q. -/
theorem matchesNext_depth
    (h : countsAt μ T j (segmentTop μ (descents μ T) q) = segmentDepth μ (descents μ T) q) :
    MatchesNext μ T j (segmentTop μ (descents μ T) q) q := by
  unfold MatchesNext nextNumber
  rw [h, segmentOffsets_top, ← Int.natCast_mul, ← Int.natCast_add, segmentDepth_rectangle,
    segmentDepth_label]
  exact ⟨rfl, rfl⟩

/-- Once the end of a cut segment has been read, its next value agrees with
the cell immediately below that cut, even though it lies in a different segment. -/
theorem matchesNext_cut (he : e ∈ descents μ T) (h : T e < T j) :
    MatchesNext μ T j (segmentTop μ (descents μ T) e) (lower μ e) := by
  have hd := (Finset.mem_filter.mp he).1
  unfold MatchesNext nextNumber
  rw [countsAt_after_cut he h, segmentOffsets_top, ← Int.natCast_mul, ← Int.natCast_add,
    Nat.succ_mul, ← add_assoc, segmentDepth_rectangle, rectangleNumber_lower hd,
    ← add_assoc, segmentDepth_label, boxLabel_lower hd]
  exact ⟨rfl, rfl⟩

/-- Before reading e, the prospective value in its segment belongs to a cell
no later than e. -/
theorem matchesNext_unread (μ : Nat.Partition n) (h : T j ≤ T e) :
    ∃ q ≤ e, MatchesNext μ T j (segmentTop μ (descents μ T) e) q := by
  obtain ⟨q, hq, he, hc⟩ := exists_segment_depth _ _ _ _ (countsAt_le_depth h μ)
  refine ⟨q, hq, ?_⟩
  rw [← he]
  exact matchesNext_depth (by rw [he, hc])

/-- The next number after at least one more occurrence is at least h_e+L. -/
theorem nextNumber_after (μ : Nat.Partition n) (h : T e < T j) :
    ((rectangleNumber μ e + width μ : ℕ) : ℤ) ≤
      nextNumber μ T j (segmentTop μ (descents μ T) e) := by
  have hm := Nat.mul_le_mul_right (width μ) (depth_lt_countsAt h μ)
  rw [nextNumber, segmentOffsets_top, ← Int.natCast_mul, ← Int.natCast_add, Int.ofNat_le]
  rw [← segmentDepth_rectangle μ (descents μ T) e, add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left hm _

end LeanSF.QtKostka
