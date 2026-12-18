module

public import Papers.QtKostka.WordOrder
public import Papers.QtKostka.AppendForms
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The values of word occurrences

Each new occurrence of a letter raises the exponent attached to its
indeterminate by one. We keep the indeterminates independent throughout
interpolation. The letter order at a prefix is obtained from the next key
of each letter, so its strict initial segments are the sets in (A.4).
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n b : ℕ} {K : Type*} [Field K]

/-- Value of the next occurrence of letter i after reading γ. -/
noncomputable def nextValue (t : K) (γ : Fin n → ℕ) (i : Fin n) : MvPolynomial (Fin n) K :=
  C (t ^ γ i) * X i

/-- Equation (A.3), using the number of occurrences strictly before a. -/
noncomputable def wordValue (t : K) (v : Fin b → Fin n) (a : Fin b) :
    MvPolynomial (Fin n) K :=
  nextValue t (prefixContent v a.val) (v a)

/-- The next key available in column i of the content. -/
def nextKey (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) (i : Fin n) : ℤ ×ₗ Fin n :=
  occurrenceHeight L y i (γ i)

/-- The set of letters with smaller next key than i at this prefix. -/
def smallerKeys (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k => nextKey L y γ k < nextKey L y γ i

/-- Next keys are distinct, even in case of ties in the first component. -/
theorem nextKey_injective (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) :
    Function.Injective (nextKey L y γ) := by
  intro i j h
  exact congrArg Prod.snd (toLex.injective h)

/-- Membership in the strict initial segment. -/
theorem mem_smallerKeys {L : ℕ} {y : Fin n → ℤ} {γ : Fin n → ℕ} {k i : Fin n} :
    k ∈ smallerKeys L y γ i ↔ nextKey L y γ k < nextKey L y γ i := by
  simp [smallerKeys]

/-- With equal old content the new comparison reduces to the two next keys. -/
theorem append_before_iff {L : ℕ} (hL : 0 < L) (y : Fin n → ℤ)
    (γ : Fin n → ℕ) (i j : Fin n) :
    ContentBefore L y (appendContent γ i) (appendContent γ j) ↔
      nextKey L y γ i < nextKey L y γ j := by
  rw [contentBefore_iff_witness, contentKeys_append, contentKeys_append]
  have hn (k : Fin n) : nextKey L y γ k ∉ contentKeys L y γ :=
    fun h => (lt_irrefl _ ((height_mem_contentKeys hL y γ k (γ k)).mp h))
  change (∃ z ∈ insert (nextKey L y γ i) (contentKeys L y γ),
    z ∉ insert (nextKey L y γ j) (contentKeys L y γ) ∧ _) ↔ _
  constructor
  · rintro ⟨z, hz, hm, he⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · apply he _ (Finset.mem_insert_self _ _)
      rw [Finset.mem_insert]
      exact fun h => h.elim (fun e => hm (Finset.mem_insert.mpr (.inl e.symm))) (hn j)
    · exact (hm (Finset.mem_insert_of_mem hz)).elim
  · intro h
    refine ⟨_, Finset.mem_insert_self _ _, ?_, fun u hu hn' => ?_⟩
    · exact fun e => (Finset.mem_insert.mp e).elim h.ne (hn i)
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact h
      · exact (hn' (Finset.mem_insert_of_mem hu)).elim

/-- Every prospective new value is a homogeneous linear polynomial. -/
theorem nextValue_homogeneous (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    (nextValue t γ i).IsHomogeneous 1 :=
  (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

/-- In particular each evaluated occurrence is homogeneous of degree one. -/
theorem wordValue_homogeneous (t : K) (v : Fin b → Fin n) (a : Fin b) :
    (wordValue t v a).IsHomogeneous 1 := nextValue_homogeneous _ _ _

/-- A new occurrence at another letter cannot have the same polynomial value. -/
theorem nextValue_injective {t : K} (ht : t ≠ 0) (γ : Fin n → ℕ) :
    Function.Injective (nextValue t γ) := by
  intro i j h
  by_contra hij
  have he := congrArg (eval (Pi.single i 1)) h
  simp [nextValue, Pi.single_eq_of_ne (Ne.symm hij), ht] at he

/-- Appending a letter leaves all existing values unchanged. -/
theorem wordValue_castSucc (t : K) (v : Fin b → Fin n) (i : Fin n) (a : Fin b) :
    wordValue t (snocWord v i) a.castSucc = wordValue t v a := by
  simp only [wordValue, Fin.val_castSucc, prefixContent_snoc _ _ a.isLt.le, snocWord_castSucc]

/-- The new last coordinate is the next value prescribed by the old word. -/
theorem wordValue_last (t : K) (v : Fin b → Fin n) (i : Fin n) :
    wordValue t (snocWord v i) (Fin.last b) = nextValue t (wordContent v) i := by
  simp only [wordValue, Fin.val_last, prefixContent_snoc _ _ le_rfl, snocWord_last, wordContent]

/-- Remove the last letter of a nonempty word. -/
def dropLastLetter (w : Fin (b+1) → Fin n) (i : Fin b) : Fin n := w i.castSucc

/-- Removing the appended letter recovers the original word. -/
theorem dropLastLetter_snoc (v : Fin b → Fin n) (i : Fin n) :
    dropLastLetter (snocWord v i) = v := funext (snocWord_castSucc v i)

/-- Every word is the extension by its last letter of its shorter prefix. -/
theorem snocWord_drop (w : Fin (b+1) → Fin n) :
    snocWord (dropLastLetter w) (w (Fin.last b)) = w :=
  Fin.snoc_init_self (α := fun _ => Fin n) w

/-- Induction step with an arbitrary appended letter, in elimination form. -/
theorem snocWord_cases {p : (Fin (b+1) → Fin n) → Prop}
    (w : Fin (b+1) → Fin n) (h : ∀ v i, p (snocWord v i)) : p w := by
  simpa only [snocWord_drop] using h (dropLastLetter w) (w (Fin.last b))

end LeanSF.QtKostka
