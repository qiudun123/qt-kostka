module

public import Papers.QtKostka.EarlierWords
public import Papers.QtKostka.SegmentCounts

/-!
# Replacement runs and the two exclusive prefix keys

The same-descent branch has singleton differences in both directions.
After a cut is removed, describe the entire fiber of each new letter,
including the joined run and the singletons after it.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {T : StandardWord n} {e f j k q : Fin n}

variable {i a : Fin n} {S : StandardWord n}

/-- The prefix belonging to S at the last differing label has exactly
one exclusive key. Reversing T and S gives the other singleton. -/
theorem exclusive_prefix_key (hs : descents μ S ⊆ D) (ht : descents μ T ⊆ D)
    (he : ∀ b, a < b → T.symm b = S.symm b) (hne : T.symm a ≠ S.symm a) :
    contentKeys (width μ) (segmentOffsets μ D) (prefixContent (segmentWord μ D S) a.val) \
      contentKeys (width μ) (segmentOffsets μ D) (prefixContent (segmentWord μ D T) a.val) =
      {cellKey μ D (T.symm a)} := by
  ext z
  rw [Finset.mem_sdiff, prefixKeys_segmentWord hs a.isLt.le, prefixKeys_segmentWord ht a.isLt.le,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hn⟩
    have hl : ¬ T q < a := fun h => hn ⟨q, h, rfl⟩
    have h : a = T q := (le_of_not_gt hl).eq_or_lt.resolve_right fun h =>
      h.not_ge ((entry_above_difference he q (.inl h)).trans_lt (show S q < a from hq)).le
    rw [h, T.symm_apply_apply]
  rintro rfl
  refine ⟨⟨_, earlier_entry_at_difference he hne, rfl⟩, ?_⟩
  rintro ⟨q,hq,heq⟩
  rw [(cellKey_strict μ D).injective heq, T.apply_symm_apply] at hq
  exact lt_irrefl _ hq

/-- Any old run except the joined one is truncated just before p. -/
theorem replacement_truncated (hi : i ∈ descentDomain μ) (hk : k < lower μ i)
    (hne : k ≠ segmentTop μ D i) (q : Fin n) :
    segmentTop μ (replacementCuts D i) q = k ↔ q < lower μ i ∧ segmentTop μ D q = k := by
  rw [replacement_letter hi]
  rcases lt_trichotomy q (lower μ i) with h | h | h
  · simp [h]
  · simp [h, Ne.symm hne]
  · simp [h.not_gt, h.ne.symm, (hk.trans h).ne.symm]

/-- The old run ending at the cut absorbs exactly p. -/
theorem replacement_joined (hi : i ∈ descentDomain μ) (hd : i ∈ D) (q : Fin n) :
    segmentTop μ (replacementCuts D i) q = segmentTop μ D i ↔
      segmentTop μ D q = segmentTop μ D i ∨ q = lower μ i := by
  rw [replacement_letter hi]
  rcases lt_trichotomy q (lower μ i) with h | h | h
  · simp [h, h.ne]
  · simp [h]
  have hl := (lt_lower hi).trans h
  have hn : segmentTop μ D q ≠ segmentTop μ D i :=
    fun he => hl.not_ge (le_of_segment_cut hd he)
  simp [h.not_gt, h.ne.symm, hn, ((uncut_top μ D i).1.trans_lt hl).ne.symm]

/-- Positions after the merge have singleton fibers, even if the
corresponding old letter was absent from the original word. -/
theorem replacement_singleton (hi : i ∈ descentDomain μ) (hk : lower μ i < k)
    (D : Finset (Fin n)) (q : Fin n) :
    segmentTop μ (replacementCuts D i) q = k ↔ q = k := by
  constructor
  · intro h
    have hl := (uncut_top μ (replacementCuts D i) q).1
    rw [h] at hl
    rwa [replacement_after hi (hk.trans_le hl)] at h
  · rintro rfl
    exact replacement_after hi hk

/-- The only possible joined edge not strictly above i is i itself. -/
theorem replacement_uncut_edge (hi : i ∈ descentDomain μ)
    (hq : q ∈ descentDomain μ) (hn : q ∉ replacementCuts D i) (hne : q ≠ i) :
    q < i ∧ q ∉ D ∧ lower μ q < lower μ i := by
  have hl : q < i := (le_of_not_gt (fun h => hn (mem_replacementCuts.mpr (.inr h)))).lt_of_ne hne
  exact ⟨hl,fun h => hn (mem_replacementCuts.mpr (.inl ⟨hl,h⟩)),lower_strict hq hi hl⟩

end LeanSF.QtKostka
