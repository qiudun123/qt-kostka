module

public import Papers.QtKostka.Segments

/-!
# Moving down an uncut column

The lower-neighbor map advances one step at a time to the end of every
uncut interval. We use this finite induction for the increase of entries
and for counting earlier positions within the segment.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {i j k : Fin n}

/-- Propagate an assertion from any cell to every later cell in its segment. -/
theorem Uncut.propagate (h : Uncut μ D i j) {P : Fin n → Prop} (hi : P i)
    (step : ∀ e, e ∈ descentDomain μ → e ∉ D → P e → P (lower μ e)) : P j := by
  suffices aux : ∀ r, ∀ u, rowAt μ u = r → Uncut μ D u j → P u → P j from
    aux _ i rfl h hi
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro u hu hs hp
    rcases hs.1.eq_or_lt with he | he
    · exact he ▸ hp
    have hd := domain_of_col he hs.2.1
    obtain ⟨hr, hc⟩ := lower_spec hd
    have hn : u ∉ D := hs.2.2 u rfl le_rfl he
    exact ih (rowAt μ (lower μ u)) (by omega) _ rfl
      (hs.finalPart (hc.trans hs.2.1) (lt_lower hd).le (lower_le_of_col he hs.2.1))
      (step u hd hn hp)

/-- Induction on each segment, restarting at every cut. -/
theorem segment_induction {P : Fin n → Prop} (μ : Nat.Partition n) (D : Finset (Fin n))
    (start : ∀ i, segmentTop μ D i = i → P i)
    (step : ∀ i, i ∈ descentDomain μ → i ∉ D → P i → P (lower μ i)) (j : Fin n) : P j :=
  (uncut_top μ D j).propagate (start _ (segmentTop_idem μ D j)) step

/-- Two cells with a common segment top lie in one column. -/
theorem same_segment_col (he : segmentTop μ D i = segmentTop μ D j) :
    colAt μ i = colAt μ j := by
  have h := (uncut_top μ D i).2.1
  rw [he] at h
  exact h.symm.trans (uncut_top μ D j).2.1

/-- Each entry increases strictly on an uncut edge of a standard filling. -/
theorem entry_lt_lower {T : StandardWord n} (hi : i ∈ descentDomain μ)
    (h : i ∉ descents μ T) : T i < T (lower μ i) := by
  apply lt_of_le_of_ne _ (T.injective.ne (lt_lower hi).ne)
  exact le_of_not_gt fun he => h (Finset.mem_filter.mpr ⟨hi, he⟩)

/-- Entries of a standard filling are strictly increasing throughout each segment. -/
theorem segment_entry_strict {T : StandardWord n}
    (hD : descents μ T ⊆ D) (he : segmentTop μ D i = segmentTop μ D j)
    (h : i < j) : T i < T j := by
  have hs := (segmentTop_eq_iff h.le).mp he
  apply lt_of_le_of_ne _ (T.injective.ne h.ne)
  exact hs.propagate (P := fun e => T i ≤ T e) le_rfl fun _ hd hn hp =>
    hp.trans (entry_lt_lower hd (fun hcut => hn (hD hcut))).le

/-- Within a segment, comparison of entries is equivalent to comparison of positions. -/
theorem segment_entry_iff {T : StandardWord n}
    (hD : descents μ T ⊆ D) (he : segmentTop μ D i = segmentTop μ D j) :
    T i < T j ↔ i < j := by
  refine ⟨fun h => ?_, segment_entry_strict hD he⟩
  rcases lt_trichotomy i j with hl | rfl | hg
  · exact hl
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge (segment_entry_strict hD he.symm hg).le).elim

/-- The positions strictly above i in its own segment. -/
noncomputable def segmentPrior (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun e => segmentTop μ D e = segmentTop μ D i ∧ e < i

/-- Membership in the upper part of a segment. -/
theorem mem_segmentPrior : k ∈ segmentPrior μ D i ↔ segmentTop μ D k = segmentTop μ D i ∧ k < i := by
  simp [segmentPrior]

/-- A top has no earlier cell belonging to the same segment. -/
theorem segmentPrior_top (h : segmentTop μ D i = i) : segmentPrior μ D i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨he, hl⟩ := mem_segmentPrior.mp hk
  exact hl.not_ge ((he.trans h) ▸ (uncut_top μ D k).1)

/-- Going down one uncut edge adds its upper endpoint to the earlier positions. -/
theorem segmentPrior_lower (hi : i ∈ descentDomain μ) (h : i ∉ D) :
    segmentPrior μ D (lower μ i) = insert i (segmentPrior μ D i) := by
  ext e
  rw [Finset.mem_insert, mem_segmentPrior, mem_segmentPrior, ← (top_lower_eq_iff hi).mpr h]
  constructor
  · rintro ⟨he, hl⟩
    rcases lt_trichotomy e i with he' | rfl | he'
    · exact .inr ⟨he, he'⟩
    · exact .inl rfl
    · exact (hl.not_ge (lower_le_of_col he' (same_segment_col he.symm))).elim
  · rintro (rfl | ⟨he, hl⟩)
    · exact ⟨rfl, lt_lower hi⟩
    · exact ⟨he, hl.trans (lt_lower hi)⟩

/-- The exact distance below the segment top in number of cells. -/
noncomputable def segmentDepth (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) : ℕ :=
  (segmentPrior μ D i).card

/-- Depth restarts at zero. -/
theorem segmentDepth_top (h : segmentTop μ D i = i) : segmentDepth μ D i = 0 := by
  simp [segmentDepth, segmentPrior_top h]

/-- Depth increases by one along an uncut edge. -/
theorem segmentDepth_lower (hi : i ∈ descentDomain μ) (h : i ∉ D) :
    segmentDepth μ D (lower μ i) = segmentDepth μ D i + 1 := by
  have hn : i ∉ segmentPrior μ D i := fun hx => lt_irrefl _ (mem_segmentPrior.mp hx).2
  rw [segmentDepth, segmentDepth, segmentPrior_lower hi h, Finset.card_insert_of_notMem hn]

/-- Counting earlier cells agrees with geometric depth in the column. -/
theorem segmentDepth_row (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) :
    rowAt μ i + segmentDepth μ D i = rowAt μ (segmentTop μ D i) := by
  apply segment_induction μ D _ _ i
  · intro k hk
    rw [segmentDepth_top hk, hk, add_zero]
  · intro k hd hn ih
    rw [segmentDepth_lower hd hn, ← (top_lower_eq_iff hd).mpr hn, ← ih]
    have := (lower_spec hd).1
    omega

end LeanSF.QtKostka
