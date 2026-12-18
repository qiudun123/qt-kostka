module

public import Papers.QtKostka.Inversion

/-!
# The degree budget and complement involution

Every ordered pair of distinct positions in increasing order is compared
once. Pairs beyond the attacking interval compare against the lower entry
of the first cell. Reversing all letters of a permutation interchanges wins
and losses in exactly this set of comparisons.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {A : Type*} [LinearOrder A]

/-- The ordered pairs of positions i strictly before j. -/
def positionPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

/-- Number of comparisons available in the degree budget. -/
theorem card_positionPairs (n : ℕ) : (positionPairs n).card = n.choose 2 := by
  rw [positionPairs, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]

/-- The pairs counted on the final line of Equation (9). -/
noncomputable def degreePairs (μ : Nat.Partition n) (w : Fin n → A) : Finset (Fin n × Fin n) :=
  (positionPairs n).filter fun p => w (comparisonIndex μ p.1 p.2) < w p.1

/-- The tail pairs at a descent of w. -/
noncomputable def descentTails (μ : Nat.Partition n) (w : Fin n → A) : Finset (Fin n × Fin n) :=
  (descents μ w ×ˢ Finset.univ).filter fun p => cutoff μ p.1 ≤ p.2.val

/-- The first sum in Equation (9), using precisely the attacking interval. -/
theorem inversionCount_eq_sum (μ : Nat.Partition n) (w : Fin n → A) :
    inversionCount μ w = ∑ i : Fin n,
      (Finset.univ.filter fun j : Fin n => i < j ∧ j.val < cutoff μ i ∧ w j < w i).card := by
  rw [inversionCount, inversionPairs, Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter, attacks_iff, and_assoc]

/-- For a nonbottom position, the tail includes the lower position itself. -/
theorem card_cutoff_tail {μ : Nat.Partition n} {i : Fin n} (hi : i ∈ descentDomain μ) :
    (Finset.univ.filter fun j : Fin n => cutoff μ i ≤ j.val).card = n - cutoff μ i := by
  have h : (Finset.univ.filter fun j : Fin n => cutoff μ i ≤ j.val) = Finset.Ici (lower μ i) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Ici, cutoff, ite_eq_left hi, Fin.le_def]
    exact and_iff_right (Finset.mem_univ _)
  rw [h, Fin.card_Ici, cutoff, ite_eq_left hi]

/-- Counting the disjoint tails in the second sum of Equation (9). -/
theorem card_descentTails (μ : Nat.Partition n) (w : Fin n → A) :
    (descentTails μ w).card = ∑ i ∈ descents μ w, (n - cutoff μ i) := by
  rw [descentTails, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← card_cutoff_tail (Finset.mem_filter.mp hi).1, Finset.card_filter]

/-- The interval-and-tail form of the degree. -/
theorem fillingDegree_eq_sums (μ : Nat.Partition n) (w : Fin n → A) :
    fillingDegree μ w = (∑ i : Fin n,
      (Finset.univ.filter fun j : Fin n => i < j ∧ j.val < cutoff μ i ∧ w j < w i).card) +
      ∑ i ∈ descents μ w, (Finset.univ.filter fun j : Fin n => cutoff μ i ≤ j.val).card := by
  rw [fillingDegree, inversionCount_eq_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi =>
    (card_cutoff_tail (Finset.mem_filter.mp hi).1).symm)

variable {μ : Nat.Partition n} {w : Fin n → A}

/-- Membership in the set of comparisons won by the first position. -/
theorem mem_degreePairs {p : Fin n × Fin n} :
    p ∈ degreePairs μ w ↔ p.1 < p.2 ∧ w (comparisonIndex μ p.1 p.2) < w p.1 := by
  simp only [degreePairs, positionPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]

/-- A tail comparison is equivalent to a strict descent at the first position. -/
theorem mem_descentTails {p : Fin n × Fin n} :
    p ∈ descentTails μ w ↔
      (p.1 ∈ descentDomain μ ∧ w (lower μ p.1) < w p.1) ∧ cutoff μ p.1 ≤ p.2.val := by
  simp only [descentTails, descents, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]

/-- The two contributions to the degree are disjoint. -/
theorem disjoint_inversions_tails (μ : Nat.Partition n) (w : Fin n → A) :
    Disjoint (inversionPairs μ w) (descentTails μ w) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact ((attacks_iff μ _ _).mp (mem_inversionPairs.mp hp).1).2.not_ge (mem_descentTails.mp hq).2

/-- The comparisons decompose into inversions and tails. -/
theorem degreePairs_eq_union (μ : Nat.Partition n) (w : Fin n → A) :
    degreePairs μ w = inversionPairs μ w ∪ descentTails μ w := by
  ext p
  rw [mem_degreePairs, Finset.mem_union, mem_inversionPairs, attacks_iff, mem_descentTails]
  by_cases h : p.2.val < cutoff μ p.1
  · rw [comparisonIndex_before h]
    simp only [h, h.not_ge, and_false, or_false, and_true]
  · have hc := le_of_not_gt h
    obtain ⟨ha, hb⟩ := comparisonIndex_after hc
    have hij : p.1 < p.2 := (lt_cutoff μ p.1).trans_le hc
    rw [hb]
    simp only [h, ha, hc, hij, and_false, and_true, false_and, true_and, false_or]

/-- Equation (9), the single pair count for arbitrary fillings. -/
theorem fillingDegree_eq_card (μ : Nat.Partition n) (w : Fin n → A) :
    fillingDegree μ w = (degreePairs μ w).card := by
  rw [degreePairs_eq_union, Finset.card_union_of_disjoint (disjoint_inversions_tails μ w),
    card_descentTails]
  rfl

/-- The degree is bounded by the number of all pairs of positions. -/
theorem fillingDegree_le (μ : Nat.Partition n) (w : Fin n → A) :
    fillingDegree μ w ≤ n.choose 2 := by
  rw [fillingDegree_eq_card, ← card_positionPairs]
  exact Finset.card_filter_le _ _

/-- The refinement in a fixed descent set is empty below its shift. -/
theorem empty_below_shift {d : ℕ} {D : Finset (Fin n)}
    (h : d < degreeShift μ D) : ¬∃ w : Fin n → A, descents μ w = D ∧ fillingDegree μ w = d := by
  rintro ⟨w, rfl, rfl⟩
  exact h.not_ge (degreeShift_le μ w)

end LeanSF.QtKostka
