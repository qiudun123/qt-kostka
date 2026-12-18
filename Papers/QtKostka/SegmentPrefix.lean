module

public import Papers.QtKostka.SegmentReplace

/-!
# Prefix key sets indexed by diagram cells

The word is indexed by entries, but its key sets can be compared using the
original cells. The first disagreement of two entire key sets suffices when
all earlier rectangle positions give identical keys.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n L : ℕ} {y : Fin n → ℤ} {μ : Nat.Partition n} {D : Finset (Fin n)}
  {S T : StandardWord n} {i j : Fin n}

/-- The intended pair (h_q,s(q)) attached to a cell with a given cut set. -/
noncomputable def cellKey (μ : Nat.Partition n) (D : Finset (Fin n)) (q : Fin n) :
    ℤ ×ₗ Fin n := toLex ((rectangleNumber μ q : ℤ), segmentTop μ D q)

/-- Cell keys are strictly increasing in rectangle order. -/
theorem cellKey_strict (μ : Nat.Partition n) (D : Finset (Fin n)) : StrictMono (cellKey μ D) := by
  intro i j hij
  rw [cellKey, cellKey, Prod.Lex.toLex_lt_toLex]
  exact .inl (Int.ofNat_lt.mpr (rectangleNumber_strict μ hij))

/-- A key from a given prefix corresponds to a cell with an entry in the prefix. -/
theorem mem_prefixKeys_at_cells (L : ℕ) (y : Fin n → ℤ) (T : StandardWord n)
    (v : Fin n → Fin n) {a : ℕ} (ha : a ≤ n) (z : ℤ ×ₗ Fin n) :
    z ∈ contentKeys L y (prefixContent v a) ↔
      ∃ q, (T q).val < a ∧ wordKey L y v (T q) = z := by
  rw [mem_prefixKeys L y v ha]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨T.symm p, by rwa [T.apply_symm_apply], by rw [T.apply_symm_apply]⟩
  · rintro ⟨q, hq, he⟩
    exact ⟨T q, hq, he⟩

/-- For a common cut set and increasing runs, the keys in each prefix are the
cell keys whose entries are present. -/
theorem prefixKeys_segmentWord (hD : descents μ T ⊆ D) {a : ℕ} (ha : a ≤ n)
    (z : ℤ ×ₗ Fin n) :
    z ∈ contentKeys (width μ) (segmentOffsets μ D) (prefixContent (segmentWord μ D T) a) ↔
      ∃ q, (T q).val < a ∧ cellKey μ D q = z := by
  rw [mem_prefixKeys_at_cells _ _ T _ ha]
  refine exists_congr fun q => and_congr Iff.rfl ?_
  rw [segmentWord_key_of_offset hD q (segmentOffsets_top _ _ _)]
  rfl

/-- For a full word the key set consists of one key from each cell. -/
theorem mem_allKeys_at_cells (L : ℕ) (y : Fin n → ℤ) (T : StandardWord n)
    (v : Fin n → Fin n) (z : ℤ ×ₗ Fin n) :
    z ∈ contentKeys L y (wordContent v) ↔ ∃ q, wordKey L y v (T q) = z := by
  simp only [wordContent, mem_prefixKeys_at_cells L y T v le_rfl, Fin.isLt, true_and]

/-- If an earlier band of keys is unchanged and at the next cell the new key lies
strictly between that band and all remaining old keys, the new word comes first. -/
theorem wordBefore_of_cell_keys {v w : Fin n → Fin n} {p : Fin n}
    (he : ∀ q, q < p → wordKey L y v (S q) = wordKey L y w (T q))
    (hl : ∀ q, q < p → wordKey L y w (T q) < wordKey L y v (S p))
    (hr : ∀ q, p ≤ q → wordKey L y v (S p) < wordKey L y w (T q)) :
    WordBefore L y v w := by
  apply wordBefore_of_content
  rw [contentBefore_iff_witness]
  refine ⟨wordKey L y v (S p), (mem_allKeys_at_cells L y S v _).mpr ⟨p, rfl⟩, ?_, ?_⟩
  · intro hm
    obtain ⟨q, hq⟩ := (mem_allKeys_at_cells L y T w _).mp hm
    rcases lt_or_ge q p with h | h
    · exact (hl q h).ne hq
    · exact (hr q h).ne hq.symm
  · intro z hz hn
    obtain ⟨q, rfl⟩ := (mem_allKeys_at_cells L y T w _).mp hz
    rcases lt_or_ge q p with h | h
    · exact (hn ((mem_allKeys_at_cells L y S v _).mpr ⟨q, he q h⟩)).elim
    · exact hr q h

end LeanSF.QtKostka
