module

public import Papers.QtKostka.WordExtension

/-!
# The initial order of the extension

This order first compares the prefix contents, then the keys of the last
letters, and finally the earlier words. We also isolate the exact pair of
content comparisons forced by a disagreement with the final word order.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n b L : ℕ} {y : Fin n → ℤ} {u v : Fin b → Fin n} {i j : Fin n}

/-- The three successive comparisons of Lemma A.4. -/
noncomputable def firstWordKey (L : ℕ) (y : Fin n → ℤ) (w : Fin (b+1) → Fin n) :
    List (ℤ ×ₗ Fin n) ×ₗ ((ℤ ×ₗ Fin n) ×ₗ Lex (Fin b → List (ℤ ×ₗ Fin n))) :=
  let v := dropLastLetter w
  toLex (keyList L y (wordContent v), toLex
    (nextKey L y (wordContent v) (w (Fin.last b)), wordOrderKey L y v))

/-- The initial order is a total order with no ties between different words. -/
theorem firstWordKey_injective (hL : 0 < L) (y : Fin n → ℤ) (b : ℕ) :
    Function.Injective (firstWordKey (b := b) L y) := by
  intro w z
  induction w using snocWord_cases with
  | h u i =>
    induction z using snocWord_cases with
    | h v j =>
      simp only [firstWordKey, dropLastLetter_snoc, snocWord_last, toLex.injective.eq_iff,
        Prod.mk.injEq]
      rintro ⟨_, h, e⟩
      obtain rfl := wordOrderKey_injective hL y b e
      obtain rfl := nextKey_injective _ _ _ h
      rfl

/-- The three clauses in the manuscript, with the common old content in the tie cases. -/
theorem firstWordKey_lt_snoc (hL : 0 < L) :
    firstWordKey L y (snocWord u i) < firstWordKey L y (snocWord v j) ↔
      ContentBefore L y (wordContent u) (wordContent v) ∨
      (wordContent u = wordContent v ∧
        (nextKey L y (wordContent u) i < nextKey L y (wordContent u) j ∨
          (i = j ∧ WordBefore L y u v))) := by
  have hs : ∑ k, wordContent u k = ∑ k, wordContent v k :=
    (sum_prefixContent u le_rfl).trans (sum_prefixContent v le_rfl).symm
  simp only [firstWordKey, dropLastLetter_snoc, snocWord_last, Prod.Lex.toLex_lt_toLex,
    (keyList_injective hL y).eq_iff, contentBefore_iff_keyList_lt hL hs, wordBefore_iff_key_lt hL]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro he
  rw [← he, (nextKey_injective L y (wordContent u)).eq_iff]

/-- A difference at full length already fixes the word comparison. -/
theorem wordBefore_of_content (h : ContentBefore L y (wordContent u) (wordContent v)) :
    WordBefore L y u v := by
  cases b with
  | zero =>
    have : u = v := Subsingleton.elim _ _
    exact (h.ne (congrArg wordContent this)).elim
  | succ b =>
    exact ⟨Fin.last b, h, fun k hk => ((Fin.le_last k).not_gt hk).elim⟩

/-- The only pairs needing an interchange satisfy both hypotheses of the append lemma. -/
theorem reversed_word_contents (hL : 0 < L)
    (h : firstWordKey L y (snocWord u i) < firstWordKey L y (snocWord v j))
    (hr : WordBefore L y (snocWord v j) (snocWord u i)) :
    ContentBefore L y (wordContent u) (wordContent v) ∧
      ContentBefore L y (appendContent (wordContent v) j) (appendContent (wordContent u) i) := by
  rw [firstWordKey_lt_snoc hL] at h
  rw [wordBefore_snoc] at hr
  rcases h with h | ⟨he, h⟩
  · refine ⟨h, hr.resolve_right fun hc => ?_⟩
    exact ((wordBefore_iff_key_lt hL).mp (wordBefore_of_content h)).not_ge
      ((wordBefore_iff_key_lt hL).mp hc.2).le
  · rw [← he, append_before_iff hL, (appendContent_injective _).eq_iff] at hr
    rcases h with h | ⟨rfl, h⟩
    · rcases hr with hr | ⟨rfl, _⟩
      · exact (h.not_ge hr.le).elim
      · exact (lt_irrefl _ h).elim
    · have h' := (hr.resolve_left (lt_irrefl _)).2
      exact (((wordBefore_iff_key_lt hL).mp h).not_ge
        ((wordBefore_iff_key_lt hL).mp h').le).elim

/-- Every earlier word in the three-clause order gives value zero. -/
theorem firstExtension_vanish {K : Type*} [Field K] {t : K} (hL : 0 < L)
    {F : (Fin b → Fin n) → WordFn n b K}
    (hf : ∀ u v, WordBefore L y v u → F u v = 0)
    (w z : Fin (b+1) → Fin n) (h : firstWordKey L y z < firstWordKey L y w) :
    firstExtension L y t F w z = 0 := by
  induction w using snocWord_cases with
  | h u i =>
    induction z using snocWord_cases with
    | h v j =>
      rw [firstExtension_eval]
      rcases (firstWordKey_lt_snoc hL).mp h with ho | ⟨he, hk | ⟨_, ho⟩⟩
      · rw [hf _ _ (wordBefore_of_content ho), zero_mul]
      · rw [← he, wordBlock_zero t hk, mul_zero]
      · rw [hf _ _ ho, zero_mul]

end LeanSF.QtKostka
