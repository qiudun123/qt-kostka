module

public import Papers.QtKostka.ReplacementRuns

/-!
# The first changed key after removing a cut

The old and new words agree below the height of p. At that height
each word has exactly one key. This locates the minimum itself, beyond
proving the strict comparison of the two words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical symmDiff

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {S T : StandardWord n} {i : Fin n}

/-- Compare two finite key sets when the first differing horizontal
slice is a singleton on both sides. -/
theorem first_changed_key {A B : Finset (ℤ ×ₗ Fin n)} {h : ℤ} {s t : Fin n}
    (h_eq : ∀ z, (ofLex z).1 < h → (z ∈ A ↔ z ∈ B))
    (ha : ∀ z, (ofLex z).1 = h → (z ∈ A ↔ z = toLex (h,s)))
    (hb : ∀ z, (ofLex z).1 = h → (z ∈ B ↔ z = toLex (h,t)))
    (hst : s < t) :
    ∃ hn : (A ∆ B).Nonempty, (A ∆ B).min' hn = toLex (h,s) ∧ toLex (h,s) ∈ A := by
  have hlt : toLex (h,s) < toLex (h,t) :=
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hst⟩)
  have hm := (ha (toLex (h,s)) rfl).mpr rfl
  have hd : toLex (h,s) ∈ A ∆ B := Finset.mem_symmDiff.mpr
    (.inl ⟨hm, fun h' => hlt.ne ((hb _ rfl).mp h')⟩)
  have hn : (A ∆ B).Nonempty := ⟨_,hd⟩
  refine ⟨hn, le_antisymm (Finset.min'_le _ _ hd) ?_, hm⟩
  have aux (z) (hz : z ∈ A ∆ B) : toLex (h,s) ≤ z := by
    rcases lt_trichotomy (ofLex z).1 h with hl | he | hg
    · rcases Finset.mem_symmDiff.mp hz with h' | h'
      · exact (h'.2 ((h_eq _ hl).mp h'.1)).elim
      · exact (h'.2 ((h_eq _ hl).mpr h'.1)).elim
    · rcases Finset.mem_symmDiff.mp hz with h' | h'
      · exact ((ha _ he).mp h'.1).ge
      · exact hlt.le.trans_eq ((hb _ he).mp h'.1).symm
    · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inl hg) :
        toLex (h,s) < toLex (ofLex z))
  exact aux _ (Finset.min'_mem _ hn)

/-- Full key set of a filling is the image of the cell keys. -/
theorem mem_filling_keys (μ : Nat.Partition n) (T : StandardWord n) (z : ℤ ×ₗ Fin n) :
    z ∈ contentKeys (width μ) (segmentOffsets μ (descents μ T)) (wordContent (fillingWord μ T)) ↔
      ∃ q, cellKey μ (descents μ T) q = z := by
  rw [mem_allKeys_at_cells _ _ T]
  simp only [fillingWord_key, cellKey]

/-- The complete comparison up to and including the height of p. -/
theorem replacement_band (hi : i ∈ descents μ T)
    (hs : descents μ S ⊆ replacementCuts (descents μ T) i) :
    let D := descents μ T
    let p := lower μ i
    let A := contentKeys (width μ) (segmentOffsets μ D)
      (wordContent (segmentWord μ (replacementCuts D i) S))
    let B := contentKeys (width μ) (segmentOffsets μ D) (wordContent (fillingWord μ T))
    let h : ℤ := rectangleNumber μ p
    (∀ z, (ofLex z).1 < h → (z ∈ A ↔ z ∈ B)) ∧
    (∀ z, (ofLex z).1 = h → (z ∈ A ↔ z = toLex (h, segmentTop μ D i))) ∧
    (∀ z, (ofLex z).1 = h → (z ∈ B ↔ z = toLex (h,p))) := by
  have hd := (Finset.mem_filter.mp hi).1
  have hmono : StrictMono (fun q => (ofLex (cellKey μ (descents μ T) q)).1) :=
    fun q r h => Int.ofNat_lt.mpr (rectangleNumber_strict μ h)
  have hmono' (q : Fin n) (h : q < lower μ i) :
      (ofLex (cellKey μ (descents μ T) q)).1 < (rectangleNumber μ (lower μ i) : ℤ) := hmono h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [mem_allKeys_at_cells _ _ S, mem_filling_keys]
    constructor
    · rintro ⟨q,rfl⟩
      rcases lt_trichotomy q (lower μ i) with h | rfl | h
      · exact ⟨q,(replacement_key_before hd hs h).symm⟩
      · rw [replacement_key_at hd hs] at hz
        exact (lt_irrefl _ hz).elim
      exact (hz.not_ge (replacement_key_after hd hs h).le).elim
    rintro ⟨q,rfl⟩
    exact ⟨q, replacement_key_before hd hs (hmono.lt_iff_lt.mp hz)⟩
  · intro z hz
    rw [mem_allKeys_at_cells _ _ S]
    constructor
    · rintro ⟨q,rfl⟩
      rcases lt_trichotomy q (lower μ i) with h | rfl | h
      · rw [replacement_key_before hd hs h] at hz
        exact ((hmono' q h).ne hz).elim
      · exact replacement_key_at hd hs
      exact ((replacement_key_after hd hs h).ne hz.symm).elim
    rintro rfl
    exact ⟨_,replacement_key_at hd hs⟩
  intro z hz
  rw [mem_filling_keys]
  have hp : cellKey μ (descents μ T) (lower μ i) =
      toLex ((rectangleNumber μ (lower μ i) : ℤ),lower μ i) := by
    rw [cellKey, top_lower_of_cut hd hi]
  constructor
  · rintro ⟨q,rfl⟩
    rw [show q = lower μ i from hmono.injective hz, hp]
  rintro rfl
  exact ⟨_,hp⟩

/-- The least difference belongs to the new word and has second component s. -/
theorem replacement_least (hi : i ∈ descents μ T)
    (hs : descents μ S ⊆ replacementCuts (descents μ T) i) :
    let D := descents μ T
    let A := contentKeys (width μ) (segmentOffsets μ D)
      (wordContent (segmentWord μ (replacementCuts D i) S))
    let B := contentKeys (width μ) (segmentOffsets μ D) (wordContent (fillingWord μ T))
    let z := toLex ((rectangleNumber μ (lower μ i) : ℤ), segmentTop μ D i)
    ∃ hn : (A ∆ B).Nonempty, (A ∆ B).min' hn = z ∧ z ∈ A := by
  obtain ⟨he,ha,hb⟩ := replacement_band hi hs
  exact first_changed_key he ha hb
    ((uncut_top μ _ i).1.trans_lt (lt_lower (Finset.mem_filter.mp hi).1))

end LeanSF.QtKostka
