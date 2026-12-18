module

public import Papers.QtKostka.SegmentInduction
public import Papers.QtKostka.WordInterpolation

/-!
# Words encoding standard fillings

We allow extra cuts as well as those at descents. This also gives a
word for the runs used to separate earlier descent sets. For every such
cut set the prefix multiplicity of the letter of a cell equals its depth.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {T : StandardWord n} {i j : Fin n}

/-- Read the segment top of each cell in the order of its entry. -/
noncomputable def segmentWord (μ : Nat.Partition n) (D : Finset (Fin n)) (T : StandardWord n) :
    Fin n → Fin n := fun a => segmentTop μ D (T.symm a)

/-- The word of Definition A.7, cutting exactly below the descents of T. -/
noncomputable def fillingWord (μ : Nat.Partition n) (T : StandardWord n) : Fin n → Fin n :=
  segmentWord μ (descents μ T) T

/-- Integer offsets y, including the high offset for every unused letter. -/
noncomputable def segmentOffsets (μ : Nat.Partition n) (D : Finset (Fin n)) (k : Fin n) : ℤ :=
  if segmentTop μ D k = k then (rectangleNumber μ k : ℤ)
  else (rectangleSize μ : ℤ) + 2 * (width μ : ℤ)

/-- The letter corresponding to cell j is exactly its segment top. -/
theorem segmentWord_apply (μ : Nat.Partition n) (D : Finset (Fin n)) (T : StandardWord n)
    (j : Fin n) : segmentWord μ D T (T j) = segmentTop μ D j := by
  rw [segmentWord, T.symm_apply_apply]

/-- Counting a letter in a prefix amounts to counting exactly those cells in its
segment with smaller entries than the prefix endpoint. -/
theorem segmentWord_prefix (μ : Nat.Partition n) (D : Finset (Fin n))
    (T : StandardWord n) (j k : Fin n) :
    prefixContent (segmentWord μ D T) (T j).val k =
      (Finset.univ.filter fun i => segmentTop μ D i = k ∧ T i < T j).card := by
  rw [prefixContent, ← Equiv.sum_comp T, Finset.card_filter]
  simp only [segmentWord_apply, Fin.lt_def, and_comm]

/-- The occurrence number at j is one more than the distance from its top. -/
theorem segmentWord_multiplicity (hD : descents μ T ⊆ D) (j : Fin n) :
    prefixContent (segmentWord μ D T) (T j).val (segmentTop μ D j) = segmentDepth μ D j := by
  rw [segmentWord_prefix, segmentDepth, segmentPrior]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  exact and_congr_right fun he => segment_entry_iff hD he

/-- In the rectangular hull each step down the segment advances the position by L. -/
theorem segmentDepth_rectangle (μ : Nat.Partition n) (D : Finset (Fin n)) (j : Fin n) :
    rectangleNumber μ (segmentTop μ D j) + segmentDepth μ D j * width μ = rectangleNumber μ j := by
  apply segment_induction μ D _ _ j
  · intro k hk
    rw [segmentDepth_top hk, hk, zero_mul, add_zero]
  · intro k hd hn ih
    rw [segmentDepth_lower hd hn, ← (top_lower_eq_iff hd).mpr hn,
      Nat.succ_mul, ← add_assoc, ih, rectangleNumber_lower hd]

/-- The offset of every segment that is actually used is the number of its top. -/
theorem segmentOffsets_top (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) :
    segmentOffsets μ D (segmentTop μ D i) = rectangleNumber μ (segmentTop μ D i) :=
  ite_eq_left (segmentTop_idem μ D i)

/-- No offset is smaller than the rectangle position of its letter. -/
theorem segmentOffsets_ge (μ : Nat.Partition n) (D : Finset (Fin n)) (i : Fin n) :
    (rectangleNumber μ i : ℤ) ≤ segmentOffsets μ D i := by
  have := (rectangleNumber_bounds μ i).2
  unfold segmentOffsets
  split <;> omega

/-- The occurrence key under any offsets that agree at its segment top. -/
theorem segmentWord_key_of_offset (hD : descents μ T ⊆ D) {y : Fin n → ℤ} (j : Fin n)
    (hy : y (segmentTop μ D j) = rectangleNumber μ (segmentTop μ D j)) :
    wordKey (width μ) y (segmentWord μ D T) (T j) =
      toLex ((rectangleNumber μ j : ℤ), segmentTop μ D j) := by
  rw [wordKey, segmentWord_apply, segmentWord_multiplicity hD, occurrenceHeight, hy]
  rw [← Int.natCast_mul, ← Int.natCast_add, segmentDepth_rectangle]

/-- The keys of v(T) in Definition A.7 are precisely (h_j,s(j)). -/
theorem fillingWord_key (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    wordKey (width μ) (segmentOffsets μ (descents μ T)) (fillingWord μ T) (T j) =
      toLex ((rectangleNumber μ j : ℤ), segmentTop μ (descents μ T) j) :=
  segmentWord_key_of_offset (Finset.Subset.refl _) j (segmentOffsets_top _ _ _)

end LeanSF.QtKostka
