module

public import Papers.QtKostka.CertifyReading
import Mathlib.Tactic.FinCases

/-!
# Shapes used in the two lists and the row examples

Use the original partitions and read their cells in French convention.
The index vectors below start at zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The partition (3,1). -/
def shape31 : Nat.Partition 4 where
  parts := ([3, 1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Ordered rows for shape (3,1). -/
theorem rows31 : (ofPartition shape31).rowLens = [3, 1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([3, 1] : List ℕ) (· ≥ ·) = [3, 1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- Reading coordinates for shape (3,1). -/
theorem cells31 (i : Fin 4) :
    rowAt shape31 i = ![1, 0, 0, 0] i ∧ colAt shape31 i = ![0, 0, 1, 2] i :=
  certifyReading shape31 _ rows31 ![1, 0, 0, 0] ![0, 0, 1, 2] (by decide)
    (by decide) (by decide) i

/-- The partition (3,2). -/
def shape32 : Nat.Partition 5 where
  parts := ([3, 2] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Ordered rows for shape (3,2). -/
theorem rows32 : (ofPartition shape32).rowLens = [3, 2] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([3, 2] : List ℕ) (· ≥ ·) = [3, 2]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- Reading coordinates for shape (3,2). -/
theorem cells32 (i : Fin 5) :
    rowAt shape32 i = ![1, 1, 0, 0, 0] i ∧ colAt shape32 i = ![0, 1, 0, 1, 2] i :=
  certifyReading shape32 _ rows32 ![1, 1, 0, 0, 0] ![0, 1, 0, 1, 2] (by decide)
    (by decide) (by decide) i

/-- The partition (3,1,1). -/
def shape311 : Nat.Partition 5 where
  parts := ([3, 1, 1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Ordered rows for shape (3,1,1). -/
theorem rows311 : (ofPartition shape311).rowLens = [3, 1, 1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([3, 1, 1] : List ℕ) (· ≥ ·) = [3, 1, 1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- Reading coordinates for shape (3,1,1). -/
theorem cells311 (i : Fin 5) :
    rowAt shape311 i = ![2, 1, 0, 0, 0] i ∧ colAt shape311 i = ![0, 0, 0, 1, 2] i :=
  certifyReading shape311 _ rows311 ![2, 1, 0, 0, 0] ![0, 0, 0, 1, 2] (by decide)
    (by decide) (by decide) i

/-- The partition (4,1). -/
def shape41 : Nat.Partition 5 where
  parts := ([4, 1] : List ℕ)
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

/-- Ordered rows for shape (4,1). -/
theorem rows41 : (ofPartition shape41).rowLens = [4, 1] := by
  rw [rowLens_ofPartition_eq_sort_parts]
  change Multiset.sort ([4, 1] : List ℕ) (· ≥ ·) = [4, 1]
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

/-- Reading coordinates for shape (4,1). -/
theorem cells41 (i : Fin 5) :
    rowAt shape41 i = ![1, 0, 0, 0, 0] i ∧ colAt shape41 i = ![0, 0, 1, 2, 3] i :=
  certifyReading shape41 _ rows41 ![1, 0, 0, 0, 0] ![0, 0, 1, 2, 3] (by decide)
    (by decide) (by decide) i

end LeanSF.QtKostka
