module

public import SymmetricFunctions.JacobiTrudiPadding

/-! Dominance of actual partition rows, with a separate partial-order interface. -/

@[expose] public section

namespace LeanSF

def partitionRowPrefix {n : ℕ} (μ : Nat.Partition n) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, partitionPaddedRow μ i

@[simp] theorem partitionRowPrefix_zero {n : ℕ} (μ : Nat.Partition n) : partitionRowPrefix μ 0 = 0 := by
  simp [partitionRowPrefix]

theorem partitionRowPrefix_succ {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    partitionRowPrefix μ (k + 1) = partitionRowPrefix μ k + partitionPaddedRow μ k := by
  exact Finset.sum_range_succ _ k

theorem partitionRowPrefix_at_length {n : ℕ} (μ : Nat.Partition n) :
    partitionRowPrefix μ (partitionLength μ) = n := by
  rw [partitionRowPrefix, ← Fin.sum_univ_eq_sum_range]
  exact partitionRow_sum μ

theorem partitionRowPrefix_stable {n : ℕ} (μ : Nat.Partition n) {k : ℕ}
    (hk : partitionLength μ ≤ k) : partitionRowPrefix μ k = n := by
  calc
    partitionRowPrefix μ k = partitionRowPrefix μ (partitionLength μ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i _ hi
      exact partitionPaddedRow_eq_zero μ (by simpa only [Finset.mem_range, not_lt] using hi)
    _ = n := partitionRowPrefix_at_length μ

theorem partitionRowPrefix_injective {n : ℕ} (μ ν : Nat.Partition n)
    (h : ∀ k, partitionRowPrefix μ k = partitionRowPrefix ν k) : μ = ν := by
  have hr (k : ℕ) : partitionPaddedRow μ k = partitionPaddedRow ν k := by
    have hs := h (k + 1)
    rw [partitionRowPrefix_succ, partitionRowPrefix_succ, h k] at hs
    exact Nat.add_left_cancel hs
  apply partitionPaddedRow_injective μ ν (N := max (partitionLength μ) (partitionLength ν))
    (le_max_left _ _) (le_max_right _ _)
  intro i
  exact hr i

/-- The right partition dominates the left: every left row prefix is at most the right prefix. -/
def partitionDominanceLE {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  ∀ k, partitionRowPrefix μ k ≤ partitionRowPrefix ν k

theorem partitionDominanceLE_refl {n : ℕ} (μ : Nat.Partition n) : partitionDominanceLE μ μ :=
  fun _ => le_rfl

theorem partitionDominanceLE_trans {n : ℕ} {μ ν ξ : Nat.Partition n}
    (hμν : partitionDominanceLE μ ν) (hνξ : partitionDominanceLE ν ξ) : partitionDominanceLE μ ξ :=
  fun k => (hμν k).trans (hνξ k)

theorem partitionDominanceLE_antisymm {n : ℕ} {μ ν : Nat.Partition n}
    (hμν : partitionDominanceLE μ ν) (hνμ : partitionDominanceLE ν μ) : μ = ν :=
  partitionRowPrefix_injective μ ν (fun k => Nat.le_antisymm (hμν k) (hνμ k))

theorem partitionDominanceLE_iff_bounded {n : ℕ} (μ ν : Nat.Partition n) :
    partitionDominanceLE μ ν ↔ ∀ k ≤ max (partitionLength μ) (partitionLength ν),
      partitionRowPrefix μ k ≤ partitionRowPrefix ν k := by
  constructor
  · exact fun h k _ => h k
  · intro h k
    by_cases hk : k ≤ max (partitionLength μ) (partitionLength ν)
    · exact h k hk
    · rw [partitionRowPrefix_stable μ (by omega), partitionRowPrefix_stable ν (by omega)]

theorem partitionDominanceLE_iff_fin {n : ℕ} (μ ν : Nat.Partition n) :
    partitionDominanceLE μ ν ↔ ∀ k : Fin (max (partitionLength μ) (partitionLength ν) + 1),
      partitionRowPrefix μ k ≤ partitionRowPrefix ν k := by
  rw [partitionDominanceLE_iff_bounded]
  constructor
  · intro h k
    exact h k (Nat.le_of_lt_succ k.isLt)
  · intro h k hk
    exact h ⟨k, Nat.lt_succ_of_le hk⟩

instance instDecidablePartitionDominance (n : ℕ) : DecidableRel (@partitionDominanceLE n) := fun μ ν =>
  decidable_of_iff
    (∀ k : Fin (max (partitionLength μ) (partitionLength ν) + 1), partitionRowPrefix μ k ≤ partitionRowPrefix ν k)
    (partitionDominanceLE_iff_fin μ ν).symm

@[instance_reducible] def partitionDominanceOrder (n : ℕ) : PartialOrder (Nat.Partition n) where
  le := partitionDominanceLE
  le_refl := partitionDominanceLE_refl
  le_trans := fun _ _ _ => partitionDominanceLE_trans
  le_antisymm := fun _ _ => partitionDominanceLE_antisymm

end LeanSF
