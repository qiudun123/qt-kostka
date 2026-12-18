module

public import Papers.QtKostka.WordOrder

/-!
# The exclusive keys of two contents

Express each one-sided difference of keys as an interval of
occurrences. Appending at the high end enlarges it by the last key.
Appending on the other side removes the first key.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical symmDiff

variable {n : ℕ} {lam : Nat.Partition n} {L : ℕ} {y : Fin n → ℤ} {γ δ : Fin n → ℕ} {i j : Fin n} {a b : ℕ}

/-- A single interval of occurrence keys for one letter. -/
noncomputable def keyRun (L : ℕ) (y : Fin n → ℤ) (i : Fin n) (a b : ℕ) :=
  (Finset.Ico a b).image (occurrenceHeight L y i)

/-- Distinct heights give exactly the difference in counts. -/
theorem card_keyRun (hL : 0 < L) (y : Fin n → ℤ) (i : Fin n) (a b : ℕ) :
    (keyRun L y i a b).card = b - a := by
  rw [keyRun, Finset.card_image_of_injective _ (occurrenceHeight_strict hL y i).injective,
    Nat.card_Ico]

/-- This includes both signs of the difference in the two-coordinate case. -/
theorem exclusive_keys (hL : 0 < L) (y : Fin n → ℤ)
    (h : ∀ k, k ≠ i → γ k ≤ δ k) :
    contentKeys L y γ \ contentKeys L y δ = keyRun L y i (δ i) (γ i) := by
  ext z
  rw [Finset.mem_sdiff,keyRun,Finset.mem_image]
  constructor
  · rintro ⟨hg,hd⟩
    obtain ⟨k,c,hc,rfl⟩ := mem_contentKeys.mp hg
    rw [height_mem_contentKeys hL] at hd
    have he : k = i := Classical.byContradiction fun hn => hd (hc.trans_le (h k hn))
    subst k
    exact ⟨c,Finset.mem_Ico.mpr ⟨not_lt.mp hd,hc⟩,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    rw [height_mem_contentKeys hL,height_mem_contentKeys hL]
    exact ⟨(Finset.mem_Ico.mp hc).2,not_lt.mpr (Finset.mem_Ico.mp hc).1⟩

/-- The initial key is the minimum of every nonempty occurrence interval. -/
theorem keyRun_least (hL : 0 < L) (y : Fin n → ℤ) (i : Fin n) (hab : a < b) :
    IsLeast (keyRun L y i a b : Set (ℤ ×ₗ Fin n)) (occurrenceHeight L y i a) := by
  constructor
  · exact Finset.mem_image.mpr ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hab⟩,rfl⟩
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact (occurrenceHeight_strict hL y i).monotone (Finset.mem_Ico.mp hc).1

/-- The growing case adds a single key, strictly larger than the least key. -/
theorem keyRun_extend (hL : 0 < L) (y : Fin n → ℤ) (i : Fin n) (hab : a < b) :
    keyRun L y i a (b+1) = insert (occurrenceHeight L y i b) (keyRun L y i a b) ∧
    occurrenceHeight L y i a < occurrenceHeight L y i b := by
  refine ⟨?_,occurrenceHeight_strict hL y i hab⟩
  have he : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
    ext c
    simp only [Finset.mem_insert,Finset.mem_Ico]
    omega
  rw [keyRun,keyRun,he,Finset.image_insert]

/-- In the shrinking case the first key is removed, including a singleton interval. -/
theorem keyRun_remove (hL : 0 < L) (y : Fin n → ℤ) (i : Fin n) (a b : ℕ) :
    keyRun L y i (a+1) b = (keyRun L y i a b).erase (occurrenceHeight L y i a) := by
  ext z
  simp only [keyRun,Finset.mem_erase,Finset.mem_image,Finset.mem_Ico]
  constructor
  · rintro ⟨c,⟨ha,hb⟩,rfl⟩
    exact ⟨(occurrenceHeight_strict hL y i ha).ne',c,⟨by omega,hb⟩,rfl⟩
  · rintro ⟨hn,c,⟨ha,hb⟩,rfl⟩
    have : c ≠ a := fun he => hn (congrArg _ he)
    exact ⟨c,⟨by omega,hb⟩,rfl⟩

/-- Appending equal new keys on both sides leaves the symmetric difference unchanged. -/
theorem append_same_symmDiff (hL : 0 < L) (y : Fin n → ℤ) (he : γ i = δ i) :
    contentKeys L y (appendContent γ i) ∆ contentKeys L y (appendContent δ i) =
      contentKeys L y γ ∆ contentKeys L y δ := by
  rw [contentKeys_append,contentKeys_append,he]
  ext z
  by_cases hz : z = occurrenceHeight L y i (δ i)
  · subst z
    simp [Finset.mem_symmDiff,height_mem_contentKeys hL,he]
  · simp [Finset.mem_symmDiff,hz]


end LeanSF.QtKostka
