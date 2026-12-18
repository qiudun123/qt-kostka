module

public import Papers.QtKostka.AppendCrossing
public import Mathlib.Data.List.Lex

/-!
# Increasing key lists

At equal total size the first key in the symmetric difference decides
the lexicographic order of the two increasing lists. We use this fact to
order contents and, subsequently, all prefixes of each word.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n L : ℕ} {y : Fin n → ℤ} {γ δ : Fin n → ℕ}

/-- Counting the keys counts all occurrences, with no repetitions between letters. -/
theorem card_contentKeys (hL : 0 < L) (y : Fin n → ℤ) (γ : Fin n → ℕ) :
    (contentKeys L y γ).card = ∑ i, γ i := by
  unfold contentKeys
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (occurrenceHeight_strict hL y i).injective,
      Finset.card_range]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, _, he⟩ := Finset.mem_image.mp hz'
    exact hij ((occurrenceHeight_eq_iff hL).mp he).1.symm

/-- Sort the key set into the increasing list of the paper. -/
noncomputable def keyList (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) : List (ℤ ×ₗ Fin n) :=
  (contentKeys L y γ).sort (· ≤ ·)

/-- No information is lost by sorting the keys. -/
theorem keyList_injective (hL : 0 < L) (y : Fin n → ℤ) : Function.Injective (keyList L y) := by
  intro γ δ he
  apply contentKeys_injective hL y
  simpa only [keyList, Finset.sort_toFinset] using congrArg List.toFinset he

/-- The first unequal terms of two increasing lists of equal length give
an element exclusive to the earlier list before every element exclusive to the later. -/
theorem exclusive_of_sorted_lt {B : Type*} [LinearOrder B] {s t : List B}
    (hs : s.Pairwise (· < ·)) (ht : t.Pairwise (· < ·))
    (hsize : s.length = t.length) (h : s < t) :
    ∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b := by
  induction s generalizing t with
  | nil =>
    have ht' : t = [] := List.length_eq_zero_iff.mp hsize.symm
    subst t
    exact (lt_irrefl _ h).elim
  | cons a s ih =>
    cases t with
    | nil => simp at hsize
    | cons b t =>
      obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
      obtain ⟨hb, ht'⟩ := List.pairwise_cons.mp ht
      rcases List.cons_lt_cons_iff.mp h with hab | ⟨rfl, hst⟩
      · have he : ∀ c ∈ b :: t, a < c := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | ht''
          · exact hab
          · exact hab.trans (hb c ht'')
        exact ⟨a, List.mem_cons_self, fun hi => lt_irrefl a (he a hi), fun c hc _ => he c hc⟩
      · obtain ⟨x, hx, hy, hz⟩ := ih hs' ht' (Nat.succ.inj hsize) hst
        refine ⟨x, List.mem_cons_of_mem _ hx, ?_, ?_⟩
        · intro hx'
          rcases List.mem_cons.mp hx' with hxa | hxt
          · exact (ha x hx).ne hxa.symm
          · exact hy hxt
        · intro c hc hn
          rcases List.mem_cons.mp hc with rfl | hct
          · exact (hn List.mem_cons_self).elim
          · exact hz c hct (fun hcs => hn (List.mem_cons_of_mem _ hcs))

/-- The first exclusive key criterion follows from comparing sorted lists. -/
theorem contentBefore_of_keyList_lt (hL : 0 < L) (hs : ∑ i, γ i = ∑ i, δ i)
    (h : keyList L y γ < keyList L y δ) : ContentBefore L y γ δ := by
  have hsize : (keyList L y γ).length = (keyList L y δ).length := by
    simp only [keyList, Finset.length_sort, card_contentKeys hL, hs]
  rw [contentBefore_iff_witness]
  simpa only [keyList, Finset.mem_sort] using exclusive_of_sorted_lt
    (contentKeys L y γ).sortedLT_sort.pairwise (contentKeys L y δ).sortedLT_sort.pairwise hsize h

/-- Comparison of contents of equal size is exactly lexicographic comparison of key lists. -/
theorem contentBefore_iff_keyList_lt (hL : 0 < L) (hs : ∑ i, γ i = ∑ i, δ i) :
    ContentBefore L y γ δ ↔ keyList L y γ < keyList L y δ := by
  refine ⟨fun h => ?_, contentBefore_of_keyList_lt hL hs⟩
  rcases lt_trichotomy (keyList L y γ) (keyList L y δ) with hl | he | hg
  · exact hl
  · exact (h.ne (keyList_injective hL y he)).elim
  · exact (h.asymm (contentBefore_of_keyList_lt hL hs.symm hg)).elim

/-- The order on contents with a fixed total, induced by their key lists. -/
noncomputable abbrev contentOrder (hL : 0 < L) (y : Fin n → ℤ) (b : ℕ) :
    LinearOrder {γ : Fin n → ℕ // ∑ k, γ k = b} :=
  LinearOrder.lift' (fun γ => keyList L y γ.val)
    (fun _ _ h => Subtype.ext (keyList_injective hL y h))

end LeanSF.QtKostka
