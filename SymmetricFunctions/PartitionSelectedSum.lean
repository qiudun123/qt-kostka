module

public import SymmetricFunctions.PartitionPrefixSum

/-! Selected sums are bounded by the actual prefix of a partition formed by removing zero parts. -/

@[expose] public section

namespace LeanSF

theorem multiset_sum_filter_ne_zero (s : Multiset ℕ) : (s.filter (· ≠ 0)).sum = s.sum := by
  have hz : (s.filter (· = 0)).sum = 0 := by simp [Multiset.sum_eq_zero_iff]
  have h := congrArg Multiset.sum (Multiset.filter_add_not (· = 0) s)
  simpa only [Multiset.sum_add, hz, zero_add] using h

theorem selected_sum_le_ofSums_prefix {n : ℕ} (s t : Multiset ℕ) (hs : s.sum = n)
    (ht : t ≤ s) (k : ℕ) (hk : t.card ≤ k) :
    t.sum ≤ partitionRowPrefix (Nat.Partition.ofSums n s hs) k := by
  have ht' : t.filter (· ≠ 0) ≤ (Nat.Partition.ofSums n s hs).parts := by
    change t.filter (· ≠ 0) ≤ s.filter (· ≠ 0)
    exact Multiset.filter_le_filter (· ≠ 0) ht
  have hc : (t.filter (· ≠ 0)).card ≤ k :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans hk
  rw [partitionRowPrefix_eq_take_sort_sum, ← multiset_sum_filter_ne_zero t]
  exact multiset_sum_le_take_sort_sum _ _ ht' k hc

theorem finite_selected_sum_le_partition_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (s : Finset ι) (k : ℕ) (hk : s.card ≤ k) :
    (∑ i ∈ s, f i) ≤ partitionRowPrefix
      (Nat.Partition.ofSums (∑ i, f i) (Finset.univ.val.map f) rfl) k := by
  have ht : s.val.map f ≤ Finset.univ.val.map f :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ s))
  exact selected_sum_le_ofSums_prefix _ _ rfl ht k (by simpa only [Multiset.card_map, Finset.card_def] using hk)

end LeanSF
