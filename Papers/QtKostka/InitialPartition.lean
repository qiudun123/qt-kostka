module

public import Papers.QtKostka.TableauLists

/-!
# The initial partition in the deletion algorithm

The single row is first in the required order. The initial multiset for it
is unchanged even at the empty shape.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The single row dominates every partition of the same size. -/
theorem single_dominates (lam : Nat.Partition n) :
    partitionDominanceLE lam (Nat.Partition.indiscrete n) := by
  have hl : partitionLength (Nat.Partition.indiscrete n) ≤ 1 := by
    by_cases hn : n = 0
    · exact (partitionLength_le_degree _).trans (by omega)
    rw [partitionLength_eq_card, Nat.Partition.indiscrete_parts hn, Multiset.card_singleton]
  intro k
  cases k with
  | zero => simp
  | succ k =>
    rw [partitionRowPrefix_stable (Nat.Partition.indiscrete n) (by omega)]
    exact CoefficientField.partitionRowPrefix_le_degree lam _

/-- There are no partitions preceding the single row in the recursive order. -/
theorem earlierShapes_single (n : ℕ) : earlierShapes (Nat.Partition.indiscrete n) = ∅ := by
  ext lam
  simp [earlierShapes]
  exact not_lt.mpr (shapeKey_le (single_dominates lam))

/-- Only the diagonal summand remains in the first step of the Kostka equation. -/
theorem kostka_sum_single (n : ℕ) (f : Nat.Partition n → ℕ) :
    (∑ lam, kostkaCount lam (partitionRow (Nat.Partition.indiscrete n)) * f lam) =
      f (Nat.Partition.indiscrete n) := by
  rw [kostka_sum_earlier, earlierShapes_single, Finset.sum_empty, add_zero]

/-- At the first partition the demand is empty and no occurrence is removed. -/
theorem descentInventory_single (μ : Nat.Partition n) (d : ℕ) :
    deletionDemand μ d (Nat.Partition.indiscrete n) = 0 ∧
    descentInventory μ d (Nat.Partition.indiscrete n) =
      descentInput μ d (Nat.Partition.indiscrete n) := by
  rw [descentInventory_sub, deletionDemand, earlierShapes_single, Finset.sum_empty]
  simp


end LeanSF.QtKostka
