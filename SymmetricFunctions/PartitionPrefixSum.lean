module

public import SymmetricFunctions.SortedPrefixSum
public import SymmetricFunctions.PartitionDominance
public import SymmetricFunctions.ExponentShapeProduct

/-! Arbitrary selected exponent sums are bounded by the corresponding actual partition row prefix. -/

@[expose] public section

namespace LeanSF

theorem partitionRowPrefix_eq_take_sort_sum {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    partitionRowPrefix μ k = ((μ.parts.sort (· ≥ ·)).take k).sum := by
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < partitionLength μ
    · have hl : k < (YoungDiagram.ofPartition μ).rowLens.length := by
        simpa only [YoungDiagram.length_rowLens, partitionLength] using hk
      rw [partitionRowPrefix_succ, ih, List.sum_take_succ _ _ hl, YoungDiagram.get_rowLens]
      rfl
    · rw [partitionRowPrefix_stable μ (by omega), List.take_of_length_le
        (by simpa only [YoungDiagram.length_rowLens, partitionLength] using (show partitionLength μ ≤ k + 1 by omega))]
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, ← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

theorem exponentSym_partition_parts {σ : Type*} [DecidableEq σ] {n : ℕ}
    (d : σ →₀ ℕ) (hn : d.degree = n) :
    (Nat.Partition.ofSym (exponentSym d hn)).parts = d.support.val.map (fun j => d j) := by
  change (d.toMultiset.dedup.map (fun j => d.toMultiset.count j)) = _
  simp_rw [Finsupp.count_toMultiset]
  rw [← Multiset.toFinset_val, Finsupp.toFinset_toMultiset]

theorem sum_exponent_le_partitionRowPrefix {σ : Type*} [DecidableEq σ] {n : ℕ}
    (d : σ →₀ ℕ) (hn : d.degree = n) (s : Finset σ) (k : ℕ) (hs : s.card ≤ k) :
    (∑ j ∈ s, d j) ≤ partitionRowPrefix (Nat.Partition.ofSym (exponentSym d hn)) k := by
  let t := (s ∩ d.support).val.map (fun j => d j)
  have ht : t ≤ (Nat.Partition.ofSym (exponentSym d hn)).parts := by
    rw [exponentSym_partition_parts]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr Finset.inter_subset_right)
  have hc : t.card ≤ k := by
    change ((s ∩ d.support).val.map (fun j => d j)).card ≤ k
    rw [Multiset.card_map]
    exact (Finset.card_le_card Finset.inter_subset_left).trans hs
  have hsum : t.sum = ∑ j ∈ s, d j := by
    change (∑ j ∈ s ∩ d.support, d j) = ∑ j ∈ s, d j
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hnot
    have hj' : j ∉ d.support := fun h => hnot (Finset.mem_inter.mpr ⟨hj, h⟩)
    by_contra h
    exact hj' (Finsupp.mem_support_iff.mpr h)
  rw [partitionRowPrefix_eq_take_sort_sum, ← hsum]
  exact multiset_sum_le_take_sort_sum _ t ht k hc

end LeanSF
