module

public import Papers.QtKostka.Rectangle

/-!
# Vertical segments separated by cuts

Two cells in one column are in the same segment exactly when none of the
edges between them is cut. The first such cell is taken in the reading
order, so it is the actual top of the segment.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {i j k : Fin n}

/-- Column interval from i down to j, without a cut after any intermediate cell. -/
def Uncut (μ : Nat.Partition n) (D : Finset (Fin n)) (i j : Fin n) : Prop :=
  i ≤ j ∧ colAt μ i = colAt μ j ∧
    ∀ e, colAt μ e = colAt μ i → i ≤ e → e < j → e ∉ D

/-- Every cell belongs to its own uncut interval. -/
theorem uncut_refl (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) :
    Uncut μ D i i :=
  ⟨le_rfl, rfl, fun _ _ hl hu => (hu.not_ge hl).elim⟩

/-- Two intervals that meet at an endpoint may be joined. -/
theorem Uncut.trans (h : Uncut μ D i j) (h' : Uncut μ D j k) : Uncut μ D i k := by
  refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun e he hl hu => ?_⟩
  rcases lt_or_ge e j with he' | he'
  · exact h.2.2 e he hl he'
  · exact h'.2.2 e (he.trans h.2.1) he' hu

/-- Restrict an uncut interval to an earlier endpoint in the column. -/
theorem Uncut.initial (h : Uncut μ D i k) (hc : colAt μ j = colAt μ k)
    (hl : i ≤ j) (hu : j ≤ k) : Uncut μ D i j :=
  ⟨hl, h.2.1.trans hc.symm, fun e he ha hb => h.2.2 e he ha (hb.trans_le hu)⟩

/-- Restrict an uncut interval to a later starting point in the column. -/
theorem Uncut.finalPart (h : Uncut μ D i k) (hc : colAt μ j = colAt μ k)
    (hl : i ≤ j) (hu : j ≤ k) : Uncut μ D j k :=
  ⟨hu, hc, fun e he ha hb => h.2.2 e ((he.trans hc).trans h.2.1.symm) (hl.trans ha) hb⟩

/-- Candidates for the start of the uncut interval ending at j. -/
noncomputable def segmentStarts (μ : Nat.Partition n) (D : Finset (Fin n)) (j : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => Uncut μ D i j

/-- Membership criterion for the possible starts. -/
theorem mem_segmentStarts : i ∈ segmentStarts μ D j ↔ Uncut μ D i j := by
  simp [segmentStarts]

/-- The top index s(j) of Definition A.7. -/
noncomputable def segmentTop (μ : Nat.Partition n) (D : Finset (Fin n)) (j : Fin n) : Fin n :=
  (segmentStarts μ D j).min' ⟨j, mem_segmentStarts.mpr (uncut_refl _ _ _)⟩

/-- The whole interval from the selected top down to j is uncut. -/
theorem uncut_top (μ : Nat.Partition n) (D : Finset (Fin n)) (j : Fin n) :
    Uncut μ D (segmentTop μ D j) j := mem_segmentStarts.mp (Finset.min'_mem _ _)

/-- The top is the earliest possible start. -/
theorem Uncut.top_le (h : Uncut μ D i j) : segmentTop μ D j ≤ i :=
  Finset.min'_le _ _ (mem_segmentStarts.mpr h)

/-- An uncut interval has the same segment top at its two endpoints. -/
theorem Uncut.top_eq (h : Uncut μ D i j) : segmentTop μ D i = segmentTop μ D j := by
  apply le_antisymm
  · exact ((uncut_top μ D j).initial h.2.1 h.top_le h.1).top_le
  · exact ((uncut_top μ D i).trans h).top_le

/-- The top of a segment is itself a top cell. -/
theorem segmentTop_idem (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) :
    segmentTop μ D (segmentTop μ D i) = segmentTop μ D i :=
  (uncut_top μ D i).top_eq

/-- Points are in the same segment precisely when the entire interval is uncut. -/
theorem segmentTop_eq_iff (h : i ≤ j) :
    segmentTop μ D i = segmentTop μ D j ↔ Uncut μ D i j := by
  refine ⟨fun he => ?_, Uncut.top_eq⟩
  have hi := uncut_top μ D i
  have hj := uncut_top μ D j
  rw [he] at hi
  exact hj.finalPart (hi.2.1.symm.trans hj.2.1) hi.1 h

/-- Membership in the same column forces the later box to be in a lower row. -/
theorem rowAt_lt_of_col (h : i < j) (hc : colAt μ i = colAt μ j) :
    rowAt μ j < rowAt μ i :=
  ((index_lt_iff μ i j).mp h).resolve_right fun e => e.2.ne hc

/-- Every earlier box of a column has a lower neighbor. -/
theorem domain_of_col (h : i < j) (hc : colAt μ i = colAt μ j) : i ∈ descentDomain μ :=
  mem_descentDomain.mpr (Nat.zero_lt_of_lt (rowAt_lt_of_col h hc))

/-- The neighbor below i is the next position in its column. -/
theorem lower_le_of_col (h : i < j) (hc : colAt μ i = colAt μ j) : lower μ i ≤ j := by
  have hr := rowAt_lt_of_col h hc
  obtain ⟨he, hcol⟩ := lower_spec (domain_of_col h hc)
  exact le_of_not_gt fun hg => by
    have := rowAt_lt_of_col hg (hc.symm.trans hcol.symm)
    omega

/-- Along a single vertical edge the two tops agree exactly when it is not cut. -/
theorem top_lower_eq_iff (hi : i ∈ descentDomain μ) :
    segmentTop μ D i = segmentTop μ D (lower μ i) ↔ i ∉ D := by
  rw [segmentTop_eq_iff (lt_lower hi).le]
  refine ⟨fun h => h.2.2 i rfl le_rfl (lt_lower hi), fun h =>
    ⟨(lt_lower hi).le, (lower_spec hi).2.symm, fun e he hl hu => ?_⟩⟩
  rcases hl.eq_or_lt with rfl | hl
  · exact h
  · exact (hu.not_ge (lower_le_of_col hl he.symm)).elim

/-- Immediately after a cut there is a new top. -/
theorem top_lower_of_cut (hi : i ∈ descentDomain μ) (hd : i ∈ D) :
    segmentTop μ D (lower μ i) = lower μ i := by
  have ht := uncut_top μ D (lower μ i)
  apply ht.1.eq_of_not_lt
  intro h
  have hc := ht.2.1.trans (lower_spec hi).2
  have hle : segmentTop μ D (lower μ i) ≤ i := by
    by_contra! he
    exact h.not_ge (lower_le_of_col he hc.symm)
  exact ht.2.2 i hc.symm hle (lt_lower hi) hd

end LeanSF.QtKostka
