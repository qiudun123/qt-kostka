module

public import Papers.QtKostka.SegmentCompare

/-!
# The next letter in a partly read or exhausted segment

Locate the next occurrence precisely, including the continuation past
the bottom of the diagram. Here "read" means strictly before the entry
of j, as in the proof of Lemma A.9.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {T : StandardWord n} {e f j k q : Fin n}

/-- Non-top letters do not occur. They retain the initial offset. -/
theorem nextNumber_not_top (h : segmentTop μ (descents μ T) k ≠ k) (j : Fin n) :
    countsAt μ T j k = 0 ∧
      nextNumber μ T j k = (rectangleSize μ : ℤ) + 2 * width μ := by
  have hc : countsAt μ T j k = 0 := by
    rw [countsAt_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q _ ⟨rfl, _⟩
    exact h (segmentTop_idem _ _ _)
  exact ⟨hc, by simp [nextNumber, hc, segmentOffsets, h]⟩

/-- Every initial part read in one segment is an upper part of that segment. -/
theorem segment_initial (hq : segmentTop μ (descents μ T) q = segmentTop μ (descents μ T) e)
    (hle : q ≤ e) (h : T e < T j) : T q < T j := by
  rcases hle.eq_or_lt with rfl | hl
  · exact h
  · exact (segment_entry_strict (Finset.Subset.refl _) hq hl).trans h

/-- In an unfinished segment distinct from that of j, take the highest
unread cell. Its depth is the prefix count and its number and label
give the next key and specialized value. -/
theorem next_at_first_unread
    (hne : k ≠ segmentTop μ (descents μ T) j)
    (hu : ∃ e, segmentTop μ (descents μ T) e = k ∧ T j ≤ T e) :
    ∃ q, segmentTop μ (descents μ T) q = k ∧ T j < T q ∧
      (∀ f, segmentTop μ (descents μ T) f = k → T j ≤ T f → q ≤ f) ∧
      countsAt μ T j k = segmentDepth μ (descents μ T) q ∧ MatchesNext μ T j k q := by
  let s := Finset.univ.filter fun e => segmentTop μ (descents μ T) e = k ∧ T j ≤ T e
  have hs : s.Nonempty := hu.imp fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  let q := s.min' hs
  obtain ⟨hq, ht⟩ := (Finset.mem_filter.mp (show q ∈ s from s.min'_mem hs)).2
  have hm (f) (hf : segmentTop μ (descents μ T) f = k) (h : T j ≤ T f) : q ≤ f := Finset.min'_le s f (Finset.mem_filter.mpr
    ⟨Finset.mem_univ f, show segmentTop μ (descents μ T) f = k from hf, show T j ≤ T f from h⟩)
  have hc : countsAt μ T j k = segmentDepth μ (descents μ T) q := by
    rw [countsAt_card, segmentDepth]
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_segmentPrior, hq]
    apply and_congr_right
    intro hf
    exact ⟨fun h => (segment_entry_iff (Finset.Subset.refl _) (hf.trans hq.symm)).mp (h.trans_le ht),
      fun hl => lt_of_not_ge fun h => hl.not_ge (hm f hf h)⟩
  refine ⟨q, hq, ht.lt_of_ne (fun h => hne (hq.symm.trans (congrArg _ (T.injective h).symm))),
    hm, hc, ?_⟩
  rw [← hq] at hc ⊢
  exact matchesNext_depth hc

/-- At the last cell of a run the next key is one rectangle width farther.
This includes the last row, where there is no next cell. -/
theorem next_exhausted (h : T e < T j)
    (hl : ∀ f, segmentTop μ (descents μ T) f = segmentTop μ (descents μ T) e → f ≤ e) :
    nextNumber μ T j (segmentTop μ (descents μ T) e) =
      ((rectangleNumber μ e + width μ : ℕ) : ℤ) ∧
    (e ∈ descents μ T ∧ T (lower μ e) < T j ∧
      MatchesNext μ T j (segmentTop μ (descents μ T) e) (lower μ e) ∨
      e ∉ descentDomain μ ∧ rectangleSize μ < rectangleNumber μ e + width μ) := by
  have hc : countsAt μ T j (segmentTop μ (descents μ T) e) = segmentDepth μ (descents μ T) e + 1 := by
    rw [countsAt_card, segmentDepth, ← Finset.card_insert_of_notMem
      (show e ∉ segmentPrior μ (descents μ T) e from fun hm => lt_irrefl _ (mem_segmentPrior.mp hm).2)]
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter, Finset.mem_insert, mem_segmentPrior, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hf, _⟩
      exact (hl f hf).eq_or_lt.imp_right fun ht => ⟨hf, ht⟩
    · rintro (rfl | ⟨hf, ht⟩)
      · exact ⟨rfl, h⟩
      · exact ⟨hf, segment_initial hf ht.le h⟩
  constructor
  · rw [nextNumber, segmentOffsets_top, hc, ← Int.natCast_mul, ← Int.natCast_add,
      Nat.succ_mul, ← add_assoc, segmentDepth_rectangle]
  by_cases hd : e ∈ descentDomain μ
  · have he : e ∈ descents μ T := by
      by_contra hn
      exact (lt_lower hd).not_ge (hl _ ((top_lower_eq_iff hd).mpr hn).symm)
    exact Or.inl ⟨he, (Finset.mem_filter.mp he).2.trans h, matchesNext_cut he h⟩
  exact Or.inr ⟨hd, rectangleNumber_bottom hd⟩

end LeanSF.QtKostka
