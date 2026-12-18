module

public import SymmetricFunctions.NaturalSubsetSum
public import SymmetricFunctions.FinitePrefixWeight

/-! Actual initial-segment sums of a permutation of finite natural indices never fall below the original initial segment. -/

@[expose] public section

namespace LeanSF

theorem finitePrefix_val_image (N k : ℕ) :
    (finitePrefix N k).image Fin.val = Finset.range (min N k) := by
  ext j
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hik := (Finset.mem_filter.mp hi).2
    have hiN := i.isLt
    omega
  · intro hj
    have hjN : j < N := lt_of_lt_of_le hj (min_le_left N k)
    refine ⟨⟨j, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact lt_of_lt_of_le hj (min_le_right N k)

theorem finitePrefix_card (N k : ℕ) : (finitePrefix N k).card = min N k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,
    finitePrefix_val_image, Finset.card_range]

theorem sum_finitePrefix_values (N k : ℕ) :
    (∑ i ∈ finitePrefix N k, i.val) = ∑ j ∈ Finset.range (finitePrefix N k).card, j := by
  calc
    (∑ i ∈ finitePrefix N k, i.val) = ∑ j ∈ (finitePrefix N k).image Fin.val, j :=
      by rw [Finset.sum_image Fin.val_injective.injOn]
    _ = ∑ j ∈ Finset.range (finitePrefix N k).card, j := by
      rw [finitePrefix_val_image, finitePrefix_card]

theorem sum_finitePrefix_perm_values (N : ℕ) (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    (∑ i ∈ finitePrefix N k, i.val) ≤ ∑ i ∈ finitePrefix N k, (σ i).val := by
  rw [sum_finitePrefix_values]
  exact sum_range_card_le_sum_injective _ _ (Fin.val_injective.comp σ.injective)

end LeanSF
