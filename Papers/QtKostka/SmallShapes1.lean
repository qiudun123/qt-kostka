module

public import Papers.QtKostka.MixedFibers
import Mathlib.Tactic.FinCases

/-!
# Diagrams of size 1

The row lengths determine the alphabet, width and reading coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The partition (1). -/
def tinyShape1 : Nat.Partition 1 where
  parts := ([1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Verified row lengths of (1). -/
theorem tinyRows1 : (ofPartition tinyShape1).rowLens = [1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([1] : List ℕ) (· ≥ ·) = [1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- The alphabet displayed in the content table agrees with the partition. -/
theorem tinyContent1 : List.ofFn (![1] : Fin 1 → ℕ) = List.ofFn (partitionRow tinyShape1) := by
  rw [partitionRow_ofFn,tinyRows1]
  rfl

/-- Width used to select the narrow diagrams. -/
theorem tinyWidth1 : width tinyShape1 = 1 := width_of_rows _ _ _ tinyRows1

/-- Both coordinates of each cell in French reading order. -/
theorem tinyCells1 (i : Fin 1) :
    rowAt tinyShape1 i = ![0] i ∧ colAt tinyShape1 i = ![0] i :=
  certifyReading _ _ tinyRows1 ![0] ![0] (by decide) (by decide) (by decide) i

end LeanSF.QtKostka
