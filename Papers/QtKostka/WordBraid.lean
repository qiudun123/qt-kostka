module

public import Papers.QtKostka.WordSquare
import Mathlib.Tactic.Module

/-!
# The three neighboring word moves

The six vectors correspond to the six possible position permutations.
We allow equal letters. The rule suppresses exchanges of equal letters
itself, so the calculation requires no independence hypothesis.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {k : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (t : R) {a b c : Fin k} (x y z u v w : V)

/-- Equality of the two local evaluations of the braid. -/
def WordRuleBraid (t : R) (a b c : Fin k) (x y z u v w : V) : Prop :=
  wordRule t a b
    (wordRule t b c (wordRule t a b x y) (wordRule t a c z v))
    (wordRule t a c (wordRule t b a y x) (wordRule t b c u w)) =
  wordRule t b c
    (wordRule t a b (wordRule t b c x z) (wordRule t a c y u))
    (wordRule t a c (wordRule t c b z x) (wordRule t a b v w))

/-- The first pair is increasing. -/
theorem wordRule_braid_rise (h : a < b) : WordRuleBraid t a b c x y z u v w := by
  unfold WordRuleBraid
  simp only [wordRule_lt t h, wordRule_gt t h]
  rcases lt_trichotomy b c with h' | rfl | h'
  · simp only [wordRule_lt t h', wordRule_lt t (h.trans h')]
  · simp only [wordRule_eq, wordRule_lt t h]
  · rcases lt_trichotomy a c with ha | rfl | ha
    · simp only [wordRule_lt t ha, wordRule_gt t h']
    · simp only [wordRule_eq, wordRule_gt t h, wordRule_lt t h]
      module
    · simp only [wordRule_gt t ha, wordRule_gt t h', wordRule_lt t h']
      module

/-- The first pair is equal. -/
theorem wordRule_braid_equal : WordRuleBraid t a a c x y z u v w := by
  unfold WordRuleBraid
  rcases lt_trichotomy a c with h | rfl | h
  · simp only [wordRule_eq, wordRule_lt t h, wordRule_gt t h]
  · simp only [wordRule_eq]
  · simp only [wordRule_eq, wordRule_lt t h, wordRule_gt t h]
    module

/-- The first pair is decreasing. -/
theorem wordRule_braid_fall (h : b < a) : WordRuleBraid t a b c x y z u v w := by
  unfold WordRuleBraid
  simp only [wordRule_lt t h, wordRule_gt t h]
  rcases lt_trichotomy b c with h' | rfl | h'
  · rcases lt_trichotomy a c with ha | rfl | ha
    · simp only [wordRule_lt t ha, wordRule_lt t h']
    · simp only [wordRule_eq, wordRule_lt t h, wordRule_gt t h]
      module
    · simp only [wordRule_gt t ha, wordRule_lt t h', wordRule_gt t h']
      module
  · simp only [wordRule_eq, wordRule_gt t h]
    module
  · simp only [wordRule_gt t h', wordRule_lt t h', wordRule_gt t (h'.trans h)]
    module

/-- Braid on the three letters in arbitrary order. -/
theorem wordRule_braid (a b c : Fin k) : WordRuleBraid t a b c x y z u v w := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact wordRule_braid_rise _ _ _ _ _ _ _ h
  · exact wordRule_braid_equal _ _ _ _ _ _ _
  · exact wordRule_braid_fall _ _ _ _ _ _ _ h

end LeanSF.QtKostka
