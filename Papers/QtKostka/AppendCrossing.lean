module

public import Papers.QtKostka.WordKeys
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Which coordinates can change when the append order reverses?

Two old contents differing only in the two appended letters cannot reverse
order. In the shrinking case, removing the least key on either side advances
both remaining first keys by the same vertical step. This gives a coordinate
outside the appended letters at which their old counts must differ.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n L : ℕ} {y : Fin n → ℤ} {γ δ : Fin n → ℕ} {i j : Fin n}

/-- Increment the count of the appended letter. -/
def appendContent (γ : Fin n → ℕ) (i : Fin n) (k : Fin n) : ℕ :=
  if k = i then γ k + 1 else γ k

/-- The order is strict, including when a symmetric difference would be empty. -/
theorem ContentBefore.ne (h : ContentBefore L y γ δ) : γ ≠ δ := by
  obtain ⟨z, hz, hn, _⟩ := contentBefore_iff_witness.mp h
  exact fun e => hn (e ▸ hz)

/-- Both contents cannot have the earliest exclusive key. -/
theorem ContentBefore.asymm (h : ContentBefore L y γ δ) : ¬ContentBefore L y δ γ := by
  intro hr
  obtain ⟨a, ha, hb, hf⟩ := contentBefore_iff_witness.mp h
  obtain ⟨b, hc, hd, hg⟩ := contentBefore_iff_witness.mp hr
  exact (hf b hc hd).not_ge (hg a ha hb).le

/-- If the order reverses when the same letter is appended on both sides,
the old multiplicities at that letter must differ. -/
theorem append_same_ne (hL : 0 < L) (h : ContentBefore L y γ δ)
    (hr : ContentBefore L y (appendContent δ i) (appendContent γ i)) : γ i ≠ δ i := by
  intro he
  obtain ⟨a, ha, hf⟩ := (contentBefore_iff hL).mp h
  obtain ⟨b, hb, hg⟩ := (contentBefore_iff hL).mp hr
  have hai : a ≠ i := fun e => ha.ne (by rw [e, he])
  have hbi : b ≠ i := by
    intro e
    simp [appendContent, e, he] at hb
  simp only [appendContent, ite_eq_right hbi] at hb
  have h' := hg a (by simp [appendContent, hai, ha])
  simp only [appendContent, ite_eq_right hbi, ite_eq_right hai] at h'
  exact (hf b hb).not_ge h'.le

/-- Equal total counts allow no imbalance outside an agreed subset. -/
theorem sum_eq_on_differences (hs : ∑ k, γ k = ∑ k, δ k) (s : Finset (Fin n))
    (ho : ∀ k, k ∉ s → γ k = δ k) : ∑ k ∈ s, γ k = ∑ k ∈ s, δ k := by
  have he : ∑ k ∈ sᶜ, γ k = ∑ k ∈ sᶜ, δ k :=
    Finset.sum_congr rfl fun k hk => ho k (Finset.mem_compl.mp hk)
  rw [← Finset.sum_add_sum_compl s γ, ← Finset.sum_add_sum_compl s δ, he] at hs
  exact Nat.add_right_cancel hs

/-- The two-coordinate case compares just the two first unmatched keys. -/
theorem compare_two (hL : 0 < L) (h : ContentBefore L y γ δ)
    (ho : ∀ k, k ≠ i → k ≠ j → γ k = δ k)
    (hj : γ j < δ j) :
    occurrenceHeight L y i (δ i) < occurrenceHeight L y j (γ j) := by
  obtain ⟨a, ha, hf⟩ := (contentBefore_iff hL).mp h
  have e : a = i := by
    by_contra hai
    by_cases haj : a = j
    · subst a
      exact ha.not_ge hj.le
    · exact ha.ne (ho a hai haj).symm
  subst a
  exact hf j hj

/-- If the multiplicities differ only at the two appended letters, the
assumed order reversal is impossible. -/
theorem append_two_impossible (hL : 0 < L) (hs : ∑ k, γ k = ∑ k, δ k)
    (hij : i ≠ j) (ho : ∀ k, k ≠ i → k ≠ j → γ k = δ k)
    (h : ContentBefore L y γ δ)
    (hr : ContentBefore L y (appendContent δ j) (appendContent γ i)) : False := by
  have he : γ i + γ j = δ i + δ j := by
    have h' := sum_eq_on_differences hs {i, j} (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ho k hk.1 hk.2)
    simpa [hij] using h'
  have hrest (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) :
      appendContent δ j k = appendContent γ i k := by
    simp [appendContent, hi, hj, ho k hi hj]
  have hs' (hi : γ i + 1 = δ i) : False := by
    apply hr.ne
    funext k
    by_cases hki : k = i
    · subst k
      simp [appendContent, hij, hi]
    by_cases hkj : k = j
    · subst k
      simp [appendContent, hij.symm]
      omega
    exact hrest k hki hkj
  rcases lt_trichotomy (δ i) (γ i) with hi | hi | hi
  · have hf := compare_two hL h ho (by omega)
    have hg := compare_two (i := j) (j := i) hL hr (fun k hj' hi' => hrest k hi' hj')
      (by simp [appendContent, hij]; omega)
    simp only [appendContent, ite_eq_right hij, ite_eq_right hij.symm] at hg
    exact hf.not_ge hg.le
  · apply h.ne
    funext k
    by_cases hki : k = i
    · exact hki ▸ hi.symm
    by_cases hkj : k = j
    · subst k
      omega
    exact ho k hki hkj
  · have hi' : γ i + 1 < δ i := lt_of_le_of_ne hi (fun he' => hs' he')
    have hf := compare_two (i := j) (j := i) hL h (fun k hj' hi'' => ho k hi'' hj')
      hi
    have hg := compare_two hL hr hrest
      (by simp [appendContent, hij.symm]; omega)
    simp only [appendContent, ite_true, occurrenceHeight_succ_lt] at hg
    exact hf.not_ge hg.le

/-- The old prefix sum difference has a nonzero coefficient outside the
support of the last-coordinate difference. -/
theorem append_outside_difference (hL : 0 < L) (hs : ∑ k, γ k = ∑ k, δ k)
    (h : ContentBefore L y γ δ)
    (hr : ContentBefore L y (appendContent δ j) (appendContent γ i)) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ δ k := by
  by_contra! ho
  by_cases hij : i = j
  · subst j
    apply append_same_ne hL h hr
    have h' := sum_eq_on_differences hs {i} fun k hk =>
      ho k (by simpa using hk) (by simpa using hk)
    simpa only [Finset.sum_singleton] using h'
  exact append_two_impossible hL hs hij ho h hr

end LeanSF.QtKostka
