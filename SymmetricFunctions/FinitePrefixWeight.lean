module

public import SymmetricFunctions.MonomialSubsetDegree
public import SymmetricFunctions.PartitionMonomial

/-! Prefix indicator weights recover exactly the row prefixes of the canonical actual partition exponent. -/

@[expose] public section

namespace LeanSF

theorem sum_fin_lt_of_zero_above (N : ℕ) (f : ℕ → ℕ) (hf : ∀ j, N ≤ j → f j = 0) (k : ℕ) :
    (∑ j : Fin N, if j.val < k then f j.val else 0) = ∑ j ∈ Finset.range k, f j := by
  change (∑ j : Fin N, (fun i : ℕ => if i < k then f i else 0) j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0) N]
  by_cases hk : k ≤ N
  · have h := Finset.sum_subset (Finset.range_mono hk)
      (f := fun j => if j < k then f j else 0) (fun j _ hj =>
        ite_eq_right (by simpa only [Finset.mem_range] using hj))
    apply h.symm.trans
    exact Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))
  · have hleft : (∑ j ∈ Finset.range N, if j < k then f j else 0) = ∑ j ∈ Finset.range N, f j :=
      Finset.sum_congr rfl (fun j hj => ite_eq_left (by have := Finset.mem_range.mp hj; omega))
    apply hleft.trans
    apply Finset.sum_subset (Finset.range_mono (show N ≤ k by omega))
    intro j _ hj
    exact hf j (by simpa only [Finset.mem_range, not_lt] using hj)

def finitePrefix (N k : ℕ) : Finset (Fin N) := Finset.univ.filter (fun j => j.val < k)

theorem card_finitePrefix_le (N k : ℕ) : (finitePrefix N k).card ≤ k := by
  have h : (finitePrefix N k).card ≤ (Finset.range k).card :=
    Finset.card_le_card_of_injOn Fin.val
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun i _ j _ hij => Fin.ext hij)
  simpa only [Finset.card_range] using h

theorem partitionRowSym_exponent {n : ℕ} (μ : Nat.Partition n) :
    (partitionRowSym μ).val.toFinsupp = partitionRowExponent μ := by
  change (partitionRowExponent μ).toMultiset.toFinsupp = _
  exact Multiset.toFinsupp.apply_symm_apply _

theorem weight_partitionRowExponent_prefix {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    Finsupp.weight (subsetWeight (finitePrefix (partitionLength μ) k)) (partitionRowExponent μ) =
      partitionRowPrefix μ k := by
  rw [weight_subsetWeight]
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (partitionLength μ) => j.val < k), partitionRow μ j) = _
  rw [Finset.sum_filter]
  change (∑ j : Fin (partitionLength μ), if j.val < k then partitionPaddedRow μ j.val else 0) = _
  exact sum_fin_lt_of_zero_above (partitionLength μ) (partitionPaddedRow μ)
    (fun j hj => partitionPaddedRow_eq_zero μ hj) k

end LeanSF
