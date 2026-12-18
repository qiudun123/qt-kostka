module

public import Papers.QtKostka.WordsFor1
import Mathlib.Tactic.FinCases

/-!
# All partitions of size 1

Use the total and the decreasing padded rows to exclude any other partition.
Each admissible pair is checked on the entire word set.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exhaustive list of the partitions in degree 1. -/
theorem smallPartitions1 (ν : Nat.Partition 1) :
    ν = tinyShape1 := by
  let a := partitionPaddedRow ν
  have ht : a 0 = 1 := by
    have he := partitionRowPrefix_stable ν (partitionLength_le_degree ν)
    rw [partitionRowPrefix_succ ν 0,
      partitionRowPrefix_zero,zero_add] at he
    exact he
  have hk : shapeKey ν = toLex (fun i : Fin 1 => a i.val) := rfl
  apply shapeKey_injective 1
  rw [hk,key_from_rows _ _ tinyRows1]
  apply congrArg toLex
  funext j
  fin_cases j; simp; omega

/-- Every diagram of width at most two in degree 1. -/
theorem suffixSize1 (lam μ : Nat.Partition 1) (_hm : width μ ≤ 2) :
    oddWords lam μ = suffixWords lam := by
  rw [smallPartitions1 lam,smallPartitions1 μ]
  exact smallSuffix1_1

end LeanSF.QtKostka
