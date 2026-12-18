module

public import Papers.QtKostka.Diagram
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Max

/-!
# Occurrence keys and the order of contents

The coordinates of a content are counts in the full alphabet. In a comparison
of two such contents, all occurrences strictly below their coordinatewise
minimum cancel. The first remaining key in any changed coordinate is the
next key for the smaller count.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped symmDiff

variable {n : ℕ}

/-- The key of occurrence c+1 of the letter k. The integer offsets are arbitrary. -/
def occurrenceHeight (L : ℕ) (y : Fin n → ℤ) (k : Fin n) (c : ℕ) : ℤ ×ₗ Fin n :=
  toLex (y k + (c : ℤ) * L, k)

/-- The actual set of keys from a content. -/
noncomputable def contentKeys (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) :
    Finset (ℤ ×ₗ Fin n) :=
  Finset.univ.biUnion fun k => (Finset.range (γ k)).image (occurrenceHeight L y k)

/-- The earliest difference of the two finite key sets belongs to the first one. -/
def ContentBefore (L : ℕ) (y : Fin n → ℤ) (γ δ : Fin n → ℕ) : Prop :=
  ∃ h : (contentKeys L y γ ∆ contentKeys L y δ).Nonempty,
    (contentKeys L y γ ∆ contentKeys L y δ).min' h ∈ contentKeys L y γ

variable {L : ℕ} {y : Fin n → ℤ} {γ δ : Fin n → ℕ}

/-- The actual step of a nonempty diagram is positive. -/
theorem width_pos {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) : 0 < width μ :=
  Nat.zero_lt_of_lt (col_lt_width (reading μ ⟨0, hn⟩))

/-- Each column of keys is strictly increasing. -/
theorem occurrenceHeight_strict (hL : 0 < L) (y : Fin n → ℤ) (k : Fin n) :
    StrictMono (occurrenceHeight L y k) := by
  intro a b hab
  rw [occurrenceHeight, occurrenceHeight, Prod.Lex.toLex_lt_toLex]
  exact .inl (add_lt_add_right (Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hab)
    (Int.ofNat_lt.mpr hL)) _)

/-- Distinct pairs of letter and occurrence number have distinct keys. -/
theorem occurrenceHeight_eq_iff (hL : 0 < L) {i j : Fin n} {a b : ℕ} :
    occurrenceHeight L y i a = occurrenceHeight L y j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have e : i = j := congrArg Prod.snd (toLex.injective h)
    subst j
    exact ⟨rfl, (occurrenceHeight_strict hL y i).injective h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Comparing two keys is unchanged by advancing both occurrences one step. -/
theorem occurrenceHeight_succ_lt (L : ℕ) (y : Fin n → ℤ) (i j : Fin n) (a b : ℕ) :
    occurrenceHeight L y i (a+1) < occurrenceHeight L y j (b+1) ↔
      occurrenceHeight L y i a < occurrenceHeight L y j b := by
  simp only [occurrenceHeight, Prod.Lex.toLex_lt_toLex, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul, ← add_assoc, add_lt_add_iff_right, add_left_inj]

/-- Membership in a key set, with the source letter and occurrence exhibited. -/
theorem mem_contentKeys {z : ℤ ×ₗ Fin n} :
    z ∈ contentKeys L y γ ↔ ∃ i c, c < γ i ∧ occurrenceHeight L y i c = z := by
  simp only [contentKeys, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]

/-- A named key occurs precisely below the indicated multiplicity. -/
theorem height_mem_contentKeys (hL : 0 < L) (y : Fin n → ℤ) (γ : Fin n → ℕ)
    (i : Fin n) (c : ℕ) :
    occurrenceHeight L y i c ∈ contentKeys L y γ ↔ c < γ i := by
  rw [mem_contentKeys]
  constructor
  · rintro ⟨j, b, hb, he⟩
    obtain ⟨rfl, rfl⟩ := (occurrenceHeight_eq_iff hL).mp he
    exact hb
  · exact fun hc => ⟨i, c, hc, rfl⟩

/-- A key set determines its content. -/
theorem contentKeys_injective (hL : 0 < L) (y : Fin n → ℤ) :
    Function.Injective (contentKeys L y) := by
  intro γ δ e
  funext i
  have h (a : ℕ) : a < γ i ↔ a < δ i := by
    rw [← height_mem_contentKeys hL y γ, ← height_mem_contentKeys hL y δ, e]
  have := h (γ i)
  have := h (δ i)
  omega

/-- The least-difference test is equivalent to finding one exclusive key
strictly before every exclusive key of the other content. -/
theorem contentBefore_iff_witness :
    ContentBefore L y γ δ ↔
      ∃ z ∈ contentKeys L y γ, z ∉ contentKeys L y δ ∧
        ∀ u ∈ contentKeys L y δ, u ∉ contentKeys L y γ → z < u := by
  let s := contentKeys L y γ
  let t := contentKeys L y δ
  constructor
  · rintro ⟨h, he⟩
    let m := (s ∆ t).min' h
    have hm : m ∈ s ∆ t := Finset.min'_mem _ h
    have hn : m ∉ t := by
      rcases Finset.mem_symmDiff.mp hm with h' | h'
      · exact h'.2
      · exact (h'.2 he).elim
    refine ⟨m, he, hn, ?_⟩
    intro u hu hnu
    exact lt_of_le_of_ne (Finset.min'_le (s ∆ t) u
      (Finset.mem_symmDiff.mpr (.inr ⟨hu, hnu⟩))) (fun e => hn (e ▸ hu))
  · rintro ⟨z, hz, hn, hf⟩
    have hm : z ∈ s ∆ t := Finset.mem_symmDiff.mpr (.inl ⟨hz, hn⟩)
    have h : (s ∆ t).Nonempty := ⟨z, hm⟩
    refine ⟨h, ?_⟩
    rcases Finset.mem_symmDiff.mp (Finset.min'_mem _ h) with hp | hp
    · exact hp.1
    · exact ((hf _ hp.1 hp.2).not_ge (Finset.min'_le _ _ hm)).elim

/-- Only the first unmatched key of each differing letter needs to be tested. -/
theorem contentBefore_iff (hL : 0 < L) :
    ContentBefore L y γ δ ↔
      ∃ i, δ i < γ i ∧ ∀ j, γ j < δ j →
        occurrenceHeight L y i (δ i) < occurrenceHeight L y j (γ j) := by
  rw [contentBefore_iff_witness]
  constructor
  · rintro ⟨z, hz, hzn, hf⟩
    obtain ⟨i, c, hc, rfl⟩ := mem_contentKeys.mp hz
    rw [height_mem_contentKeys hL] at hzn
    refine ⟨i, by omega, ?_⟩
    intro j hj
    apply lt_of_le_of_lt ((occurrenceHeight_strict hL y i).monotone (le_of_not_gt hzn))
    exact hf _ ((height_mem_contentKeys hL y δ j _).mpr hj)
      (fun h => lt_irrefl _ ((height_mem_contentKeys hL y γ j _).mp h))
  · rintro ⟨i, hi, hf⟩
    refine ⟨_, (height_mem_contentKeys hL y γ i _).mpr hi,
      fun h => lt_irrefl _ ((height_mem_contentKeys hL y δ i _).mp h), ?_⟩
    intro z hz hzn
    obtain ⟨j, c, hc, rfl⟩ := mem_contentKeys.mp hz
    rw [height_mem_contentKeys hL] at hzn
    exact (hf j (by omega)).trans_le ((occurrenceHeight_strict hL y j).monotone
      (le_of_not_gt hzn))

end LeanSF.QtKostka
