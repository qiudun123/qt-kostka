module

public import Papers.QtKostka.SegmentPrefix

/-!
# A smaller word on a fixed descent fiber

At the largest entry a with changed position, the position in the earlier
filling S is later in reading order. All prefixes including a have equal
key sets. At length a-1 (zero-based a.val), the key exclusive to S is the
one at the smaller of the two positions.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {S T : StandardWord n} {a : Fin n}

/-- The first difference in the reversed tuple of positions. -/
theorem position_key_difference (h : positionKey T < positionKey S) :
    ∃ a, T.symm a < S.symm a ∧ ∀ b, a < b → T.symm b = S.symm b := by
  change ∃ i : Fin n, (∀ j : Fin n, j < i → T.symm j.rev = S.symm j.rev) ∧
    T.symm i.rev < S.symm i.rev at h
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i.rev, he, fun b hb => ?_⟩
  have h' : b.rev < i := by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hb
  simpa only [Fin.rev_rev] using hi b.rev h'

/-- A cell with an entry larger than the last difference has the same entry on both sides. -/
theorem entry_above_difference (he : ∀ b, a < b → T.symm b = S.symm b)
    (q : Fin n) (h : a < T q ∨ a < S q) : T q = S q := by
  rcases h with hl | hr
  · have heq := he (T q) hl
    rw [T.symm_apply_apply] at heq
    exact (S.apply_symm_apply (T q)).symm.trans (congrArg S heq.symm)
  · have heq := he (S q) hr
    rw [S.symm_apply_apply] at heq
    exact (congrArg T heq.symm).trans (T.apply_symm_apply (S q))

/-- In S the cell containing a in T has an entry strictly smaller than a. -/
theorem earlier_entry_at_difference (he : ∀ b, a < b → T.symm b = S.symm b)
    (hne : T.symm a ≠ S.symm a) : S (T.symm a) < a := by
  rcases lt_trichotomy (S (T.symm a)) a with h | h | h
  · exact h
  · exact (hne (S.injective (h.trans (S.apply_symm_apply a).symm))).elim
  · have h' := entry_above_difference he (T.symm a) (.inr h)
    rw [T.apply_symm_apply] at h'
    exact (h.ne h').elim

/-- At every larger prefix length the counts agree for each segment. -/
theorem equal_segment_prefixes (he : ∀ b, a < b → T.symm b = S.symm b)
    (μ : Nat.Partition n) (D : Finset (Fin n)) {m : ℕ} (hm : a.val < m) :
    prefixContent (segmentWord μ D S) m = prefixContent (segmentWord μ D T) m := by
  funext k
  unfold prefixContent
  conv_lhs => rw [← Equiv.sum_comp S]
  conv_rhs => rw [← Equiv.sum_comp T]
  refine Finset.sum_congr rfl fun q _ => ?_
  have heq : (S q).val < m ↔ (T q).val < m := by
    by_cases h : a < T q ∨ a < S q
    · rw [entry_above_difference he q h]
    · omega
  simp only [segmentWord_apply, heq]

/-- The smaller position supplies a witness in the symmetric difference of the
two key sets at length a-1, before every exclusive key of the other prefix. -/
theorem earlier_segment_content (hs : descents μ S ⊆ D) (ht : descents μ T ⊆ D)
    (he : ∀ b, a < b → T.symm b = S.symm b) (ha : T.symm a < S.symm a) :
    ContentBefore (width μ) (segmentOffsets μ D)
      (prefixContent (segmentWord μ D S) a.val) (prefixContent (segmentWord μ D T) a.val) := by
  rw [contentBefore_iff_witness]
  refine ⟨cellKey μ D (T.symm a), ?_, ?_, ?_⟩
  · exact (prefixKeys_segmentWord hs a.isLt.le _).mpr
      ⟨_, earlier_entry_at_difference he ha.ne, rfl⟩
  · intro h
    obtain ⟨q, hq, heq⟩ := (prefixKeys_segmentWord ht a.isLt.le _).mp h
    rw [(cellKey_strict μ D).injective heq, T.apply_symm_apply] at hq
    exact lt_irrefl _ hq
  · intro z hz hn
    obtain ⟨q, hq, rfl⟩ := (prefixKeys_segmentWord ht a.isLt.le _).mp hz
    have hq' : ¬ S q < a :=
      fun h => hn ((prefixKeys_segmentWord hs a.isLt.le _).mpr ⟨q, h, rfl⟩)
    have heq : S q = a := by
      rcases (le_of_not_gt hq').eq_or_lt with h | h
      · exact h.symm
      · have h' := entry_above_difference he q (.inr h)
        exact ((show T q < a from hq).not_ge (h'.symm ▸ h.le)).elim
    have hpos : q = S.symm a := S.injective (heq.trans (S.apply_symm_apply a).symm)
    rw [hpos]
    exact cellKey_strict μ D ha

/-- The complete same-cut comparison. -/
theorem earlier_segmentWord (hs : descents μ S ⊆ D) (ht : descents μ T ⊆ D)
    (h : positionKey T < positionKey S) :
    WordBefore (width μ) (segmentOffsets μ D) (segmentWord μ D S) (segmentWord μ D T) := by
  obtain ⟨a, ha, he⟩ := position_key_difference h
  have hpos : 0 < a.val := Nat.zero_lt_of_lt (earlier_entry_at_difference he ha.ne)
  let p : Fin n := ⟨a.val - 1, by omega⟩
  have hp : p.val + 1 = a.val := Nat.sub_add_cancel hpos
  refine ⟨p, ?_, fun j hj => equal_segment_prefixes he μ D (by omega)⟩
  rw [hp]
  exact earlier_segment_content hs ht he ha

end LeanSF.QtKostka
