module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Diagrams of size 3

The row lengths determine the alphabet, width and reading coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The partition (1,1,1). -/
def tinyShape111 : Nat.Partition 3 where
  parts := ([1,1,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (1,1,1). -/
theorem tinyRows111 : (ofPartition tinyShape111).rowLens = [1,1,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([1,1,1] : List ℕ) (· ≥ ·) = [1,1,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent111 : List.ofFn (![1,1,1] : Fin 3 → ℕ) = List.ofFn (partitionRow tinyShape111) := by
  rw [partitionRow_ofFn,tinyRows111]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth111 : width tinyShape111 = 1 := width_of_rows _ _ _ tinyRows111

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells111 (i : Fin 3) :
    rowAt tinyShape111 i = ![2,1,0] i ∧ colAt tinyShape111 i = ![0,0,0] i :=
  certifyReading _ _ tinyRows111 ![2,1,0] ![0,0,0] (by decide) (by decide) (by decide) i

/-- The partition (2,1). -/
def tinyShape21 : Nat.Partition 3 where
  parts := ([2,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (2,1). -/
theorem tinyRows21 : (ofPartition tinyShape21).rowLens = [2,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([2,1] : List ℕ) (· ≥ ·) = [2,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent21 : List.ofFn (![2,1] : Fin 2 → ℕ) = List.ofFn (partitionRow tinyShape21) := by
  rw [partitionRow_ofFn,tinyRows21]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth21 : width tinyShape21 = 2 := width_of_rows _ _ _ tinyRows21

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells21 (i : Fin 3) :
    rowAt tinyShape21 i = ![1,0,0] i ∧ colAt tinyShape21 i = ![0,0,1] i :=
  certifyReading _ _ tinyRows21 ![1,0,0] ![0,0,1] (by decide) (by decide) (by decide) i

/-- The partition (3). -/
def tinyShape3 : Nat.Partition 3 where
  parts := ([3] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (3). -/
theorem tinyRows3 : (ofPartition tinyShape3).rowLens = [3] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([3] : List ℕ) (· ≥ ·) = [3]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent3 : List.ofFn (![3] : Fin 1 → ℕ) = List.ofFn (partitionRow tinyShape3) := by
  rw [partitionRow_ofFn,tinyRows3]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth3 : width tinyShape3 = 3 := width_of_rows _ _ _ tinyRows3

end LeanSF.QtKostka
