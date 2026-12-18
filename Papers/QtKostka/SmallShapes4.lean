module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Diagrams of size 4

The row lengths determine the alphabet, width and reading coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The partition (1,1,1,1). -/
def tinyShape1111 : Nat.Partition 4 where
  parts := ([1,1,1,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (1,1,1,1). -/
theorem tinyRows1111 : (ofPartition tinyShape1111).rowLens = [1,1,1,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([1,1,1,1] : List ℕ) (· ≥ ·) = [1,1,1,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent1111 : List.ofFn (![1,1,1,1] : Fin 4 → ℕ) = List.ofFn (partitionRow tinyShape1111) := by
  rw [partitionRow_ofFn,tinyRows1111]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth1111 : width tinyShape1111 = 1 := width_of_rows _ _ _ tinyRows1111

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells1111 (i : Fin 4) :
    rowAt tinyShape1111 i = ![3,2,1,0] i ∧ colAt tinyShape1111 i = ![0,0,0,0] i :=
  certifyReading _ _ tinyRows1111 ![3,2,1,0] ![0,0,0,0] (by decide) (by decide) (by decide) i

/-- The partition (2,1,1). -/
def tinyShape211 : Nat.Partition 4 where
  parts := ([2,1,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (2,1,1). -/
theorem tinyRows211 : (ofPartition tinyShape211).rowLens = [2,1,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([2,1,1] : List ℕ) (· ≥ ·) = [2,1,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent211 : List.ofFn (![2,1,1] : Fin 3 → ℕ) = List.ofFn (partitionRow tinyShape211) := by
  rw [partitionRow_ofFn,tinyRows211]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth211 : width tinyShape211 = 2 := width_of_rows _ _ _ tinyRows211

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells211 (i : Fin 4) :
    rowAt tinyShape211 i = ![2,1,0,0] i ∧ colAt tinyShape211 i = ![0,0,0,1] i :=
  certifyReading _ _ tinyRows211 ![2,1,0,0] ![0,0,0,1] (by decide) (by decide) (by decide) i

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent22 : List.ofFn (![2,2] : Fin 2 → ℕ) = List.ofFn (partitionRow squareShape) := by
  rw [partitionRow_ofFn,squareShape_rows]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth22 : width squareShape = 2 := width_of_rows _ _ _ squareShape_rows

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells22 (i : Fin 4) :
    rowAt squareShape i = ![1,1,0,0] i ∧ colAt squareShape i = ![0,1,0,1] i :=
  certifyReading _ _ squareShape_rows ![1,1,0,0] ![0,1,0,1] (by decide) (by decide) (by decide) i

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent31 : List.ofFn (![3,1] : Fin 2 → ℕ) = List.ofFn (partitionRow shape31) := by
  rw [partitionRow_ofFn,rows31]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth31 : width shape31 = 3 := width_of_rows _ _ _ rows31

/-- The partition (4). -/
def tinyShape4 : Nat.Partition 4 where
  parts := ([4] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (4). -/
theorem tinyRows4 : (ofPartition tinyShape4).rowLens = [4] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([4] : List ℕ) (· ≥ ·) = [4]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent4 : List.ofFn (![4] : Fin 1 → ℕ) = List.ofFn (partitionRow tinyShape4) := by
  rw [partitionRow_ofFn,tinyRows4]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth4 : width tinyShape4 = 4 := width_of_rows _ _ _ tinyRows4

end LeanSF.QtKostka
