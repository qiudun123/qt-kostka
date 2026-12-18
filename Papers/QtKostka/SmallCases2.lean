module

public import Papers.QtKostka.WordsFor11
public import Papers.QtKostka.WordsFor2
import Mathlib.Tactic.FinCases

/-!
# All partitions of size 2

Use the total and the decreasing padded rows to exclude any other partition.
Each admissible pair is checked on the entire word set.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exhaustive list of the partitions in degree 2. -/
theorem smallPartitions2 (ν : Nat.Partition 2) :
    ν = tinyShape11 ∨
      ν = tinyShape2 := by
  let a := partitionPaddedRow ν
  have ht : a 0 + a 1 = 2 := by
    have he := partitionRowPrefix_stable ν (partitionLength_le_degree ν)
    rw [partitionRowPrefix_succ ν 1,
      partitionRowPrefix_succ ν 0,
      partitionRowPrefix_zero,zero_add] at he
    exact he
  have h1 : a 1 ≤ a 0 := partitionPaddedRow_antitone ν (by decide : 0 ≤ 1)
  have hk : shapeKey ν = toLex (fun i : Fin 2 => a i.val) := rfl
  have e0 : a 0 = 1 ∨ a 0 = 2 := by omega
  rcases e0 with e0 | e0
  · left
    apply shapeKey_injective 2
    rw [hk,key_from_rows _ _ tinyRows11]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · right
    apply shapeKey_injective 2
    rw [hk,key_from_rows _ _ tinyRows2]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega

/-- Every diagram of width at most two in degree 2. -/
theorem suffixSize2 (lam μ : Nat.Partition 2) (hm : width μ ≤ 2) :
    oddWords lam μ = suffixWords lam := by
  rcases smallPartitions2 μ with rfl | rfl
  · rcases smallPartitions2 lam with rfl | rfl
    · exact smallSuffix11_11
    · exact smallSuffix11_2
  · rcases smallPartitions2 lam with rfl | rfl
    · exact smallSuffix2_11
    · exact smallSuffix2_2

end LeanSF.QtKostka
