module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Diagrams of size 2

The row lengths determine the alphabet, width and reading coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The partition (1,1). -/
def tinyShape11 : Nat.Partition 2 where
  parts := ([1,1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (1,1). -/
theorem tinyRows11 : (ofPartition tinyShape11).rowLens = [1,1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([1,1] : List ℕ) (· ≥ ·) = [1,1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent11 : List.ofFn (![1,1] : Fin 2 → ℕ) = List.ofFn (partitionRow tinyShape11) := by
  rw [partitionRow_ofFn,tinyRows11]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth11 : width tinyShape11 = 1 := width_of_rows _ _ _ tinyRows11

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells11 (i : Fin 2) :
    rowAt tinyShape11 i = ![1,0] i ∧ colAt tinyShape11 i = ![0,0] i :=
  certifyReading _ _ tinyRows11 ![1,0] ![0,0] (by decide) (by decide) (by decide) i

/-- The partition (2). -/
def tinyShape2 : Nat.Partition 2 where
  parts := ([2] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (2). -/
theorem tinyRows2 : (ofPartition tinyShape2).rowLens = [2] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([2] : List ℕ) (· ≥ ·) = [2]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent2 : List.ofFn (![2] : Fin 1 → ℕ) = List.ofFn (partitionRow tinyShape2) := by
  rw [partitionRow_ofFn,tinyRows2]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth2 : width tinyShape2 = 2 := width_of_rows _ _ _ tinyRows2

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells2 (i : Fin 2) :
    rowAt tinyShape2 i = ![0,0] i ∧ colAt tinyShape2 i = ![0,1] i :=
  certifyReading _ _ tinyRows2 ![0,0] ![0,1] (by decide) (by decide) (by decide) i

end LeanSF.QtKostka
