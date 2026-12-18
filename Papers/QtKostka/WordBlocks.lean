module

public import Papers.QtKostka.WordUniqueness
public import Papers.QtKostka.PlacementCancellation

/-!
# Adjacent tests for monotone blocks

Both tests apply to words with repetitions and to arbitrary block
sizes. An interval of length zero contributes no inequalities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
  {w : Fin n → Fin k}

/-- Weak increase on every interval of positions belonging to one part of β. -/
def BlockWeak (β : Fin l → ℕ) (w : Fin n → Fin k) : Prop :=
  ∀ a, MonotoneOn w (↑(labelBlock n β a) : Set (Fin n))

/-- Strict increase on every interval, as required for the basis of Lemma 5.1. -/
def BlockStrict (β : Fin l → ℕ) (w : Fin n → Fin k) : Prop :=
  ∀ a, StrictMonoOn w (↑(labelBlock n β a) : Set (Fin n))

/-- The internal edges suffice for any transitive comparison on letters. -/
theorem internal_chain {p : Fin k → Fin k → Prop}
    (ht : ∀ {a b c}, p a b → p b c → p a c)
    (h : ∀ i, Internal β i → p (w (smallLetter i)) (w (largeLetter i)))
    {a : Fin l} {i j : Fin n} (hi : i ∈ labelBlock n β a) (hj : j ∈ labelBlock n β a)
    (hij : i < j) : p (w i) (w j) := by
  generalize hd : j.val - i.val = d
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    let u : Fin (n-1) := ⟨i.val, by omega⟩
    have hs : smallLetter u = i := rfl
    have he : (largeLetter u).val = i.val + 1 := rfl
    have hl : i < largeLetter u := hs ▸ smallLetter_lt u
    have hr : largeLetter u ≤ j := by omega
    have hu := labelBlock_between hi hj hl.le hr
    have hh := h u ⟨a, by rw [hs]; exact hi, hu⟩
    rw [hs] at hh
    rcases hr.eq_or_lt with h' | h'
    · rwa [h'] at hh
    exact ht hh (ih (j.val - (largeLetter u).val) (by omega) hu h' rfl)

/-- Weak increase is equivalent to the absence of an internal descent. -/
theorem blockWeak_iff :
    BlockWeak β w ↔ ∀ i, Internal β i → w (smallLetter i) ≤ w (largeLetter i) := by
  constructor
  · rintro h i ⟨a,hs,hl⟩
    exact h a hs hl (smallLetter_lt i).le
  · intro h a i hi j hj hij
    rcases hij.eq_or_lt with rfl | hh
    · exact le_rfl
    exact internal_chain (w := w) (p := (· ≤ ·)) le_trans h hi hj hh

/-- Strict increase is equivalent to strict increase across each internal edge. -/
theorem blockStrict_iff :
    BlockStrict β w ↔ ∀ i, Internal β i → w (smallLetter i) < w (largeLetter i) := by
  constructor
  · rintro h i ⟨a,hs,hl⟩
    exact h a hs hl (smallLetter_lt i)
  · intro h a i hi j hj hij
    exact internal_chain (w := w) (p := (· < ·)) lt_trans h hi hj hij

/-- A strictly increasing word is already weakly sorted on all blocks. -/
theorem BlockStrict.weak (h : BlockStrict β w) : BlockWeak β w := fun a => (h a).monotoneOn

/-- In a sorted word every failure of strict increase is visible at a pair of neighbors. -/
theorem BlockWeak.repeated (hw : BlockWeak β w) (h : ¬ BlockStrict β w) :
    ∃ i, Internal β i ∧ w (smallLetter i) = w (largeLetter i) := by
  rw [blockStrict_iff] at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,hi,le_antisymm (blockWeak_iff.mp hw i hi) he⟩

/-- An unsorted block contains an internal descent at which sorting can proceed. -/
theorem not_blockWeak (hw : ¬ BlockWeak β w) :
    ∃ i, Internal β i ∧ w (largeLetter i) < w (smallLetter i) := by
  simpa only [blockWeak_iff, not_forall, not_le, exists_prop] using hw

end LeanSF.QtKostka
