module

public import Papers.QtKostka.SegmentPrefix

/-!
# A strictly smaller descent set

Comparison uses the offsets of the original filling throughout. Through
the joined edge the new keys have the same rectangle numbers. At the
lower endpoint the second coordinate decreases strictly.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {S T : StandardWord n}
  {i q : Fin n}

/-- Through p the new top is always an old segment top. -/
theorem replacement_offset (hi : i ∈ descentDomain μ) (hq : q ≤ lower μ i) :
    segmentOffsets μ D (segmentTop μ (replacementCuts D i) q) =
      rectangleNumber μ (segmentTop μ (replacementCuts D i) q) := by
  rcases hq.eq_or_lt with rfl | hq
  · rw [replacement_at hi, segmentOffsets_top]
  · rw [replacement_before hi hq, segmentOffsets_top]

/-- The keys of cells strictly before p are unchanged. -/
theorem replacement_key_before (hi : i ∈ descentDomain μ)
    (hs : descents μ S ⊆ replacementCuts D i) (hq : q < lower μ i) :
    wordKey (width μ) (segmentOffsets μ D) (segmentWord μ (replacementCuts D i) S) (S q) =
      cellKey μ D q := by
  rw [segmentWord_key_of_offset hs q (replacement_offset hi hq.le), replacement_before hi hq]
  rfl

/-- The critical new key is (h_p,s(i)). -/
theorem replacement_key_at (hi : i ∈ descentDomain μ)
    (hs : descents μ S ⊆ replacementCuts D i) :
    wordKey (width μ) (segmentOffsets μ D) (segmentWord μ (replacementCuts D i) S)
      (S (lower μ i)) =
      toLex ((rectangleNumber μ (lower μ i) : ℤ), segmentTop μ D i) := by
  rw [segmentWord_key_of_offset hs _ (replacement_offset hi le_rfl), replacement_at hi]

/-- Every later letter has first component strictly above h_p, including
those that were not old segment tops. -/
theorem replacement_key_after (hi : i ∈ descentDomain μ)
    (hs : descents μ S ⊆ replacementCuts D i) (hq : lower μ i < q) :
    (rectangleNumber μ (lower μ i) : ℤ) <
      (ofLex (wordKey (width μ) (segmentOffsets μ D)
        (segmentWord μ (replacementCuts D i) S) (S q))).1 := by
  have ht := replacement_after (D := D) hi hq
  rw [wordKey, segmentWord_apply, segmentWord_multiplicity hs, segmentDepth_top ht, ht]
  simpa only [occurrenceHeight, ofLex_toLex, Nat.cast_zero, zero_mul, add_zero] using
    (Int.ofNat_lt.mpr (rectangleNumber_strict μ hq)).trans_le (segmentOffsets_ge μ D q)

/-- At an old cut, all smaller rectangle numbers match, and the first changed
key belongs to the new content. -/
theorem replacement_word_before (hi : i ∈ descents μ T)
    (hs : descents μ S ⊆ replacementCuts (descents μ T) i) :
    WordBefore (width μ) (segmentOffsets μ (descents μ T))
      (segmentWord μ (replacementCuts (descents μ T) i) S) (fillingWord μ T) := by
  have hd := (Finset.mem_filter.mp hi).1
  apply wordBefore_of_cell_keys (p := lower μ i) (S := S) (T := T)
  · intro q hq
    exact (replacement_key_before hd hs hq).trans (fillingWord_key μ T q).symm
  · intro q hq
    rw [fillingWord_key, replacement_key_at hd hs, Prod.Lex.toLex_lt_toLex]
    exact .inl (Int.ofNat_lt.mpr (rectangleNumber_strict μ hq))
  · intro q hq
    rw [replacement_key_at hd hs, fillingWord_key, Prod.Lex.toLex_lt_toLex]
    rcases hq.eq_or_lt with he | hl
    · subst q
      exact .inr ⟨rfl, ((uncut_top μ (descents μ T) i).1.trans_lt (lt_lower hd)).trans_eq
        (top_lower_of_cut hd hi).symm⟩
    · exact .inl (Int.ofNat_lt.mpr (rectangleNumber_strict μ hl))

end LeanSF.QtKostka
