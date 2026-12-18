module

public import Papers.QtKostka.SegmentCompare

/-!
# Counting the smaller letters

The contribution at one entry is the number of degree pairs ending at its
cell. Decomposing into the disjoint attacking and tail intervals recovers
the two summands in the proof of Lemma A.9.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ}

/-- Equality of the two counts at the fixed position j via the segment-top bijection. -/
theorem card_smallerAt (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    (smallerAt μ T j).card = (Finset.univ.filter fun i => (i, j) ∈ degreePairs μ T).card := by
  symm
  apply Finset.card_bij (fun i _ => segmentTop μ (descents μ T) i)
  · exact fun i hi => degreePair_smallerAt (Finset.mem_filter.mp hi).2
  · exact fun i hi k hk => degreePair_unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
  · intro k hk
    obtain ⟨i, he, hi⟩ := smallerAt_degreePair hk
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hi⟩

/-- The explicit two-summand formula in the proof of Lemma A.9. -/
theorem smallerAt_budget (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    (smallerAt μ T j).card =
      (Finset.univ.filter fun i => i < j ∧ j.val < cutoff μ i ∧ T j < T i).card +
        ((descents μ T).filter fun i => cutoff μ i ≤ j.val).card := by
  let s := Finset.univ.filter fun i => i < j ∧ j.val < cutoff μ i ∧ T j < T i
  let u := (descents μ T).filter fun i => cutoff μ i ≤ j.val
  have he : (Finset.univ.filter fun i => (i, j) ∈ degreePairs μ T) = s ∪ u := by
    ext i
    simp only [s, u, degreePairs_eq_union, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and, mem_inversionPairs, attacks_iff, mem_descentTails, descents, and_assoc]
  have hd : Disjoint s u := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    exact (Finset.mem_filter.mp hi).2.2.1.not_ge (Finset.mem_filter.mp hu).2
  rw [card_smallerAt, he, Finset.card_union_of_disjoint hd]

/-- Summing over cells or over entries counts the same family of factors. -/
theorem fillingWord_degree_sum (μ : Nat.Partition n) (T : StandardWord n) :
    wordDegree (width μ) (segmentOffsets μ (descents μ T)) (fillingWord μ T) =
      ∑ j, (smallerAt μ T j).card := by
  rw [wordDegree, ← Equiv.sum_comp T]
  apply Finset.sum_congr rfl
  intro j _
  rw [fillingWord, segmentWord_apply]
  rfl

/-- The exponent count of the word agrees with d(T), for all diagrams. -/
theorem fillingWord_degree (μ : Nat.Partition n) (T : StandardWord n) :
    wordDegree (width μ) (segmentOffsets μ (descents μ T)) (fillingWord μ T) =
      fillingDegree μ T := by
  rw [fillingWord_degree_sum, fillingDegree_eq_card]
  simp only [card_smallerAt, Finset.card_filter, mem_degreePairs]
  rw [degreePairs, positionPairs, Finset.filter_filter, Finset.card_filter, Finset.sum_product,
    Finset.sum_comm]

end LeanSF.QtKostka
