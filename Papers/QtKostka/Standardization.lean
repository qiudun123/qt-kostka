module

public import Papers.QtKostka.Content
public import Papers.QtKostka.Complement

/-!
# Standardization by ordered occurrences

The rank is taken in the lexicographic order of the letter and its tie key.
The two tie keys are the reading position and its reversal. The block
bijections proved below also apply to contents with zero multiplicities.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k}

/-- The letter and a tie key specifying an order on the occurrences. -/
def occurrenceKey (w : Fin n → Fin k) (t : StandardWord n) (i : Fin n) : Fin k ×ₗ Fin n :=
  toLex (w i, t i)

/-- The tie key is a permutation, so no two keys coincide. -/
theorem occurrenceKey_injective (w : Fin n → Fin k) (t : StandardWord n) :
    Function.Injective (occurrenceKey w t) := by
  intro i j h
  exact t.injective (congrArg Prod.snd (toLex.injective h))

/-- Order the occurrences first by letter, then by the chosen tie key. -/
noncomputable abbrev occurrenceOrder (w : Fin n → Fin k) (t : StandardWord n) :
    LinearOrder (Fin n) :=
  LinearOrder.lift' (occurrenceKey w t) (occurrenceKey_injective w t)

/-- Reading positions are sent to the ranks of their occurrences. -/
noncomputable def labelOccurrences (w : Fin n → Fin k) (t : StandardWord n) : StandardWord n :=
  (@Fintype.orderIsoFinOfCardEq (Fin n) (occurrenceOrder w t) _ n
    (Fintype.card_fin n)).toEquiv.symm

/-- Pairwise comparison of the actual ranks, including ties. -/
theorem labelOccurrences_lt (w : Fin n → Fin k) (t : StandardWord n) (i j : Fin n) :
    labelOccurrences w t i < labelOccurrences w t j ↔
      w i < w j ∨ w i = w j ∧ t i < t j := by
  let e := @Fintype.orderIsoFinOfCardEq (Fin n) (occurrenceOrder w t) _ n (Fintype.card_fin n)
  have he : labelOccurrences w t i < labelOccurrences w t j ↔
      occurrenceKey w t i < occurrenceKey w t j :=
    @OrderIso.lt_iff_lt (Fin n) (Fin n) (occurrenceOrder w t).toPartialOrder.toPreorder
      _ (RelIso.symm e) i j
  exact he.trans Prod.Lex.toLex_lt_toLex

/-- Every tie order gives a genuine refinement. -/
theorem labelOccurrences_refines (hw : HasContent α w) (t : StandardWord n) :
    IsRefinement α w (labelOccurrences w t) :=
  refinement_of_order hw fun i j h => (labelOccurrences_lt w t i j).mpr (.inl h)

/-- The standardized word, with occurrences of each letter labeled from left to right. -/
noncomputable def standardize (w : Fin n → Fin k) : StandardWord n :=
  labelOccurrences w (Equiv.refl _)

/-- The opposite refinement, labeling each letter from right to left. -/
noncomputable def reverseStandardize (w : Fin n → Fin k) : StandardWord n :=
  labelOccurrences w Fin.revPerm

/-- The increasing refinement uses every prescribed label once. -/
theorem standardize_refines (hw : HasContent α w) : IsRefinement α w (standardize w) :=
  labelOccurrences_refines hw _

/-- The decreasing refinement uses every prescribed label once. -/
theorem reverseStandardize_refines (hw : HasContent α w) :
    IsRefinement α w (reverseStandardize w) :=
  labelOccurrences_refines hw _

/-- The permutation of ranks for left-to-right standardization. -/
theorem standardize_lt (w : Fin n → Fin k) (i j : Fin n) :
    standardize w i < standardize w j ↔ w i < w j ∨ w i = w j ∧ i < j :=
  labelOccurrences_lt w (Equiv.refl _) i j

/-- The permutation of ranks for right-to-left standardization. -/
theorem reverseStandardize_lt (w : Fin n → Fin k) (i j : Fin n) :
    reverseStandardize w i < reverseStandardize w j ↔ w i < w j ∨ w i = w j ∧ j < i := by
  rw [reverseStandardize, labelOccurrences_lt, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Increasing order inside each block is exactly the standardization condition. -/
def IncreasingOccurrences (w : Fin n → Fin k) (T : StandardWord n) : Prop :=
  ∀ i j, i < j → w i = w j → T i < T j

/-- Decreasing order inside each block is the opposite tie rule. -/
def DecreasingOccurrences (w : Fin n → Fin k) (T : StandardWord n) : Prop :=
  ∀ i j, i < j → w i = w j → T j < T i

/-- The increasing refinement exists and is unique. -/
theorem standardize_unique (hw : HasContent α w) (T : StandardWord n) :
    IsRefinement α w T ∧ IncreasingOccurrences w T ↔ T = standardize w := by
  constructor
  · rintro ⟨h, hinc⟩
    apply standardWord_ext
    intro i j
    rw [standardize_lt]
    constructor
    · intro ht
      rcases lt_trichotomy (w i) (w j) with hl | he | hg
      · exact .inl hl
      · refine .inr ⟨he, ?_⟩
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hlt
        · exact (lt_irrefl _ ht).elim
        · exact (ht.not_ge (hinc _ _ hgt he.symm).le).elim
      · exact (ht.not_ge (h.lt hg).le).elim
    · exact fun a => a.elim h.lt fun p => hinc i j p.2 p.1
  · rintro rfl
    exact ⟨standardize_refines hw, fun i j h he => (standardize_lt w i j).mpr (.inr ⟨he, h⟩)⟩

/-- The decreasing refinement exists and is unique. -/
theorem reverseStandardize_unique (hw : HasContent α w) (T : StandardWord n) :
    IsRefinement α w T ∧ DecreasingOccurrences w T ↔ T = reverseStandardize w := by
  constructor
  · rintro ⟨h, hdec⟩
    apply standardWord_ext
    intro i j
    rw [reverseStandardize_lt]
    constructor
    · intro ht
      rcases lt_trichotomy (w i) (w j) with hl | he | hg
      · exact .inl hl
      · refine .inr ⟨he, ?_⟩
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (ht.not_ge (hdec i j hlt he).le).elim
        · exact (lt_irrefl _ ht).elim
        · exact hgt
      · exact (ht.not_ge (h.lt hg).le).elim
    · exact fun a => a.elim h.lt fun p => hdec j i p.2 p.1.symm
  · rintro rfl
    exact ⟨reverseStandardize_refines hw,
      fun i j h he => (reverseStandardize_lt w j i).mpr (.inr ⟨he.symm, h⟩)⟩

/-- Every refinement lies between the two tie orders on every forward pair. -/
theorem refinement_comparison {T : StandardWord n} (h : IsRefinement α w T)
    {i j : Fin n} (hij : i < j) :
    (standardize w j < standardize w i ↔ w j < w i) ∧
    (w j < w i → T j < T i) ∧ (T j < T i → w j ≤ w i) ∧
    (w j ≤ w i ↔ reverseStandardize w j < reverseStandardize w i) := by
  rw [standardize_lt, reverseStandardize_lt]
  exact ⟨by simp [hij.not_gt], h.lt, fun ht => le_of_not_gt fun he =>
    ht.not_ge (h.lt he).le, by simp [hij, le_iff_lt_or_eq]⟩

/-- Strict descents are preserved by left-to-right standardization. -/
theorem descents_standardize (μ : Nat.Partition n) (w : Fin n → Fin k) :
    descents μ (standardize w) = descents μ w := by
  ext i
  simp only [descents, Finset.mem_filter, standardize_lt]
  exact and_congr_right fun hi => by simp [(lt_lower hi).not_gt]

/-- Strict descents of the opposite refinement are the original weak descents. -/
theorem descents_reverseStandardize (μ : Nat.Partition n) (w : Fin n → Fin k) :
    descents μ (reverseStandardize w) = weakDescents μ w := by
  ext i
  simp only [descents, weakDescents, Finset.mem_filter, reverseStandardize_lt]
  exact and_congr_right fun hi => by simp [lt_lower hi, le_iff_lt_or_eq]

/-- Inversion pairs are preserved, with no exceptions for equal adjacent letters. -/
theorem inversionPairs_standardize (μ : Nat.Partition n) (w : Fin n → Fin k) :
    inversionPairs μ (standardize w) = inversionPairs μ w := by
  ext p
  rw [mem_inversionPairs, mem_inversionPairs, standardize_lt, attacks_iff]
  exact and_congr_right fun hi => by simp [hi.1.not_gt]

/-- The inversion count before arm correction is preserved. -/
theorem inversionCount_standardize (μ : Nat.Partition n) (w : Fin n → Fin k) :
    inversionCount μ (standardize w) = inversionCount μ w := by
  rw [inversionCount, inversionCount, inversionPairs_standardize]

/-- Degree is preserved by standardization. -/
theorem fillingDegree_standardize (μ : Nat.Partition n) (w : Fin n → Fin k) :
    fillingDegree μ (standardize w) = fillingDegree μ w := by
  rw [fillingDegree, fillingDegree, inversionCount_standardize, descents_standardize]

/-- The two extrema under inclusion bound every refinement. -/
theorem refinement_descents (μ : Nat.Partition n) {T : StandardWord n}
    (h : IsRefinement α w T) : descents μ w ⊆ descents μ T ∧ descents μ T ⊆ weakDescents μ w := by
  constructor
  · intro i hi
    obtain ⟨hd, hw⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hd, h.lt hw⟩
  · intro i hi
    obtain ⟨hd, ht⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hd, (refinement_comparison h (lt_lower hd)).2.2.1 ht⟩

/-- The family of descent sets attained by actual block refinements. -/
def refinementDescents (μ : Nat.Partition n) (α : Fin k → ℕ) (w : Fin n → Fin k) :
    Set (Finset (Fin n)) :=
  {D | ∃ T, IsRefinement α w T ∧ descents μ T = D}

/-- Lemma 2.10 with both extrema taken in the inclusion order on finite sets. -/
def StandardizationLemma : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (α : Fin k → ℕ) (w : Fin n → Fin k),
    HasContent α w →
    descents μ (standardize w) = descents μ w ∧
    inversionCount μ (standardize w) = inversionCount μ w ∧
    fillingDegree μ (standardize w) = fillingDegree μ w ∧
    IsLeast (refinementDescents μ α w) (descents μ w) ∧
    IsGreatest (refinementDescents μ α w) (weakDescents μ w)

/-- Equations (17) and (18) for any content and any partition of the word length. -/
theorem standardizationLemma : StandardizationLemma := by
  intro n k μ α w hw
  refine ⟨descents_standardize μ w, inversionCount_standardize μ w, fillingDegree_standardize μ w,
    ⟨⟨_, standardize_refines hw, descents_standardize μ w⟩, ?_⟩,
    ⟨⟨_, reverseStandardize_refines hw, descents_reverseStandardize μ w⟩, ?_⟩⟩
  · rintro _ ⟨T, ht, rfl⟩
    exact (refinement_descents μ ht).1
  · rintro _ ⟨T, ht, rfl⟩
    exact (refinement_descents μ ht).2

end LeanSF.QtKostka
