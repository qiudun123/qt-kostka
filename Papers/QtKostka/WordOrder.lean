module

public import Papers.QtKostka.WordPrefixes
public import Mathlib.Order.PiLex

/-!
# Word order from the longest unequal prefix

We compare the longest prefix with differing contents, including the full
word among the prefixes. When two words are extended, only the new full
contents are inspected before the old comparison is used again.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n b L : ℕ} {y : Fin n → ℤ} {v w : Fin b → Fin n}

/-- The comparison at the largest prefix length with unequal contents. -/
def WordBefore (L : ℕ) (y : Fin n → ℤ) (v w : Fin b → Fin n) : Prop :=
  ∃ i : Fin b, ContentBefore L y (prefixContent v (i.val+1)) (prefixContent w (i.val+1)) ∧
    ∀ j : Fin b, i < j → prefixContent v (j.val+1) = prefixContent w (j.val+1)

/-- Increasing key lists of all nonempty prefixes, starting with the longest. -/
noncomputable def wordOrderKey (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) :
    Lex (Fin b → List (ℤ ×ₗ Fin n)) :=
  toLex fun i => keyList L y (prefixContent v (i.rev.val+1))

/-- The sequence distinguishes arbitrary words, including those with repeated letters. -/
theorem wordOrderKey_injective (hL : 0 < L) (y : Fin n → ℤ) (b : ℕ) :
    Function.Injective (wordOrderKey (b := b) L y) := by
  intro v w h
  apply word_eq_of_prefixes
  intro i
  have hi := congrFun (toLex.injective h) i.rev
  simp only [Fin.rev_rev] at hi
  exact keyList_injective hL y hi

/-- Lexicographic comparison gives precisely Definition A.2(2). -/
theorem wordBefore_iff_key_lt (hL : 0 < L) :
    WordBefore L y v w ↔ wordOrderKey L y v < wordOrderKey L y w := by
  change _ ↔ ∃ i : Fin b, (∀ j : Fin b, j < i →
    keyList L y (prefixContent v (j.rev.val+1)) = keyList L y (prefixContent w (j.rev.val+1))) ∧
    keyList L y (prefixContent v (i.rev.val+1)) < keyList L y (prefixContent w (i.rev.val+1))
  have hc (i : Fin b) := contentBefore_iff_keyList_lt (y := y) hL
    ((sum_prefixContent v i.isLt).trans (sum_prefixContent w i.isLt).symm)
  constructor
  · rintro ⟨i, ho, he⟩
    refine ⟨i.rev, fun j hj => congrArg _ (he j.rev ?_), ?_⟩
    · simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hj
    · simpa only [Fin.rev_rev] using (hc i).mp ho
  · rintro ⟨i, he, ho⟩
    refine ⟨i.rev, (hc i.rev).mpr ho, fun j hj => ?_⟩
    have hj' : j.rev < i := by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hj
    simpa only [Fin.rev_rev] using keyList_injective hL y (he j.rev hj')

/-- The induced total order on all words of length b, for local use. -/
noncomputable abbrev wordOrder (hL : 0 < L) (y : Fin n → ℤ) (b : ℕ) :
    LinearOrder (Fin b → Fin n) :=
  LinearOrder.lift' (wordOrderKey L y) (wordOrderKey_injective hL y b)

/-- Compare extended words first by their full contents, then by their old prefixes. -/
theorem wordBefore_snoc (i j : Fin n) :
    WordBefore L y (snocWord v i) (snocWord w j) ↔
      ContentBefore L y (appendContent (wordContent v) i) (appendContent (wordContent w) j) ∨
      (appendContent (wordContent v) i = appendContent (wordContent w) j ∧ WordBefore L y v w) := by
  rw [← wordContent_snoc, ← wordContent_snoc]
  constructor
  · rintro ⟨p, hp, he⟩
    induction p using Fin.lastCases with
    | last => exact .inl hp
    | cast q =>
      refine .inr ⟨he _ (Fin.castSucc_lt_last q), q, ?_, fun r hr => ?_⟩
      · simpa only [Fin.val_castSucc, prefixContent_snoc _ _ q.isLt] using hp
      · simpa only [Fin.val_castSucc, prefixContent_snoc _ _ r.isLt] using
          he r.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hr)
  · rintro (hf | ⟨hf, p, hp, he⟩)
    · exact ⟨Fin.last b, hf, fun q hq => (Fin.le_last q |>.not_gt <| hq).elim⟩
    · refine ⟨p.castSucc, ?_, fun q hq => ?_⟩
      · simpa only [Fin.val_castSucc, prefixContent_snoc _ _ p.isLt] using hp
      · induction q using Fin.lastCases with
        | last => exact hf
        | cast r =>
          simpa only [Fin.val_castSucc, prefixContent_snoc _ _ r.isLt] using
            he r (Fin.castSucc_lt_castSucc_iff.mp hq)

/-- The key of an occurrence computed from the preceding letters. -/
def wordKey (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) (a : Fin b) : ℤ ×ₗ Fin n :=
  occurrenceHeight L y (v a) (prefixContent v a.val (v a))

/-- Appending one letter adds precisely its next key. -/
theorem contentKeys_append (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) (i : Fin n) :
    contentKeys L y (appendContent γ i) =
      insert (occurrenceHeight L y i (γ i)) (contentKeys L y γ) := by
  ext z
  rw [Finset.mem_insert, mem_contentKeys, mem_contentKeys]
  constructor
  · rintro ⟨j, c, hc, rfl⟩
    by_cases e : j = i
    · subst j
      simp only [appendContent, ite_true] at hc
      rcases (Nat.lt_succ_iff.mp hc).eq_or_lt with he | hl
      · exact .inl (by rw [he])
      · exact .inr ⟨i, c, hl, rfl⟩
    · exact .inr ⟨j, c, by simpa [appendContent, e] using hc, rfl⟩
  · rintro (rfl | ⟨j, c, hc, rfl⟩)
    · exact ⟨i, γ i, by simp [appendContent], rfl⟩
    · exact ⟨j, c, hc.trans_le (by unfold appendContent; split <;> omega), rfl⟩

/-- The key set of each prefix consists of the actual keys read so far. -/
theorem mem_prefixKeys (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n)
    {a : ℕ} (ha : a ≤ b) (z : ℤ ×ₗ Fin n) :
    z ∈ contentKeys L y (prefixContent v a) ↔ ∃ p : Fin b, p.val < a ∧ wordKey L y v p = z := by
  induction a with
  | zero => simp [prefixContent_zero, mem_contentKeys]
  | succ a ih =>
    let i : Fin b := ⟨a, ha⟩
    change z ∈ contentKeys L y (prefixContent v (i.val+1)) ↔ _
    rw [prefixContent_succ, contentKeys_append, Finset.mem_insert, ih (by omega)]
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self _, rfl⟩
      · exact ⟨p, Nat.lt_succ_of_lt hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases (Nat.lt_succ_iff.mp hp).eq_or_lt with he | hl
      · have : p = i := Fin.ext he
        subst p
        exact .inl rfl
      · exact .inr ⟨p, hl, rfl⟩

/-- The occurrence keys of the word form exactly the key set of its content. -/
theorem image_wordKey (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) :
    Finset.univ.image (wordKey L y v) = contentKeys L y (wordContent v) := by
  ext z
  simp only [wordContent, mem_prefixKeys L y v le_rfl, Finset.mem_image, Finset.mem_univ,
    Fin.isLt, true_and]

/-- Each position contributes a distinct occurrence key. -/
theorem wordKey_injective (hL : 0 < L) (y : Fin n → ℤ) (v : Fin b → Fin n) :
    Function.Injective (wordKey L y v) := by
  apply Set.injOn_univ.mp
  rw [← Finset.coe_univ]
  apply Finset.card_image_iff.mp
  rw [image_wordKey, card_contentKeys hL, wordContent, sum_prefixContent v le_rfl]
  simp

end LeanSF.QtKostka
