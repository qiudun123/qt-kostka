module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Diagrams of size 5

The row lengths determine the alphabet, width and reading coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The partition (1,1,1,1,1). -/
def tinyShape11111 : Nat.Partition 5 where
  parts := ([1,1,1,1,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (1,1,1,1,1). -/
theorem tinyRows11111 : (ofPartition tinyShape11111).rowLens = [1,1,1,1,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([1,1,1,1,1] : List ℕ) (· ≥ ·) = [1,1,1,1,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent11111 : List.ofFn (![1,1,1,1,1] : Fin 5 → ℕ) = List.ofFn (partitionRow tinyShape11111) := by
  rw [partitionRow_ofFn,tinyRows11111]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth11111 : width tinyShape11111 = 1 := width_of_rows _ _ _ tinyRows11111

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells11111 (i : Fin 5) :
    rowAt tinyShape11111 i = ![4,3,2,1,0] i ∧ colAt tinyShape11111 i = ![0,0,0,0,0] i :=
  certifyReading _ _ tinyRows11111 ![4,3,2,1,0] ![0,0,0,0,0] (by decide) (by decide) (by decide) i

/-- The partition (2,1,1,1). -/
def tinyShape2111 : Nat.Partition 5 where
  parts := ([2,1,1,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (2,1,1,1). -/
theorem tinyRows2111 : (ofPartition tinyShape2111).rowLens = [2,1,1,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([2,1,1,1] : List ℕ) (· ≥ ·) = [2,1,1,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent2111 : List.ofFn (![2,1,1,1] : Fin 4 → ℕ) = List.ofFn (partitionRow tinyShape2111) := by
  rw [partitionRow_ofFn,tinyRows2111]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth2111 : width tinyShape2111 = 2 := width_of_rows _ _ _ tinyRows2111

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells2111 (i : Fin 5) :
    rowAt tinyShape2111 i = ![3,2,1,0,0] i ∧ colAt tinyShape2111 i = ![0,0,0,0,1] i :=
  certifyReading _ _ tinyRows2111 ![3,2,1,0,0] ![0,0,0,0,1] (by decide) (by decide) (by decide) i

/-- The partition (2,2,1). -/
def tinyShape221 : Nat.Partition 5 where
  parts := ([2,2,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (2,2,1). -/
theorem tinyRows221 : (ofPartition tinyShape221).rowLens = [2,2,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([2,2,1] : List ℕ) (· ≥ ·) = [2,2,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent221 : List.ofFn (![2,2,1] : Fin 3 → ℕ) = List.ofFn (partitionRow tinyShape221) := by
  rw [partitionRow_ofFn,tinyRows221]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth221 : width tinyShape221 = 2 := width_of_rows _ _ _ tinyRows221

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells221 (i : Fin 5) :
    rowAt tinyShape221 i = ![2,1,1,0,0] i ∧ colAt tinyShape221 i = ![0,0,1,0,1] i :=
  certifyReading _ _ tinyRows221 ![2,1,1,0,0] ![0,0,1,0,1] (by decide) (by decide) (by decide) i

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent311 : List.ofFn (![3,1,1] : Fin 3 → ℕ) = List.ofFn (partitionRow shape311) := by
  rw [partitionRow_ofFn,rows311]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth311 : width shape311 = 3 := width_of_rows _ _ _ rows311

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells311 (i : Fin 5) :
    rowAt shape311 i = ![2,1,0,0,0] i ∧ colAt shape311 i = ![0,0,0,1,2] i :=
  certifyReading _ _ rows311 ![2,1,0,0,0] ![0,0,0,1,2] (by decide) (by decide) (by decide) i

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent32 : List.ofFn (![3,2] : Fin 2 → ℕ) = List.ofFn (partitionRow shape32) := by
  rw [partitionRow_ofFn,rows32]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth32 : width shape32 = 3 := width_of_rows _ _ _ rows32

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells32 (i : Fin 5) :
    rowAt shape32 i = ![1,1,0,0,0] i ∧ colAt shape32 i = ![0,1,0,1,2] i :=
  certifyReading _ _ rows32 ![1,1,0,0,0] ![0,1,0,1,2] (by decide) (by decide) (by decide) i

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent41 : List.ofFn (![4,1] : Fin 2 → ℕ) = List.ofFn (partitionRow shape41) := by
  rw [partitionRow_ofFn,rows41]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth41 : width shape41 = 4 := width_of_rows _ _ _ rows41

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent5 : List.ofFn (![5] : Fin 1 → ℕ) = List.ofFn (partitionRow shape5) := by
  rw [partitionRow_ofFn,rows5]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth5 : width shape5 = 5 := width_of_rows _ _ _ rows5

end LeanSF.QtKostka
