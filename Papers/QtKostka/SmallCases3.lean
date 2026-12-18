module

public import Papers.QtKostka.WordsFor111
public import Papers.QtKostka.WordsFor21
public import Papers.QtKostka.WordsFor3
import Mathlib.Tactic.FinCases

/-!
# All partitions of size 3

Use the total and the decreasing padded rows to exclude any other partition.
Each admissible pair is checked on the entire word set.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exhaustive list of the partitions in degree 3. -/
theorem smallPartitions3 (ν : Nat.Partition 3) :
    ν = tinyShape111 ∨
      ν = tinyShape21 ∨
      ν = tinyShape3 := by
  let a := partitionPaddedRow ν
  have ht : a 0 + a 1 + a 2 = 3 := by
    have he := partitionRowPrefix_stable ν (partitionLength_le_degree ν)
    rw [partitionRowPrefix_succ ν 2,
      partitionRowPrefix_succ ν 1,
      partitionRowPrefix_succ ν 0,
      partitionRowPrefix_zero,zero_add] at he
    exact he
  have h1 : a 1 ≤ a 0 := partitionPaddedRow_antitone ν (by decide : 0 ≤ 1)
  have h2 : a 2 ≤ a 1 := partitionPaddedRow_antitone ν (by decide : 1 ≤ 2)
  have hk : shapeKey ν = toLex (fun i : Fin 3 => a i.val) := rfl
  have e0 : a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 := by omega
  rcases e0 with e0 | e0 | e0
  · left
    apply shapeKey_injective 3
    rw [hk,key_from_rows _ _ tinyRows111]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · right; left
    apply shapeKey_injective 3
    rw [hk,key_from_rows _ _ tinyRows21]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · right; right
    apply shapeKey_injective 3
    rw [hk,key_from_rows _ _ tinyRows3]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega

/-- Every diagram of width at most two in degree 3. -/
theorem suffixSize3 (lam μ : Nat.Partition 3) (hm : width μ ≤ 2) :
    oddWords lam μ = suffixWords lam := by
  rcases smallPartitions3 μ with rfl | rfl | rfl
  · rcases smallPartitions3 lam with rfl | rfl | rfl
    · exact smallSuffix111_111
    · exact smallSuffix111_21
    · exact smallSuffix111_3
  · rcases smallPartitions3 lam with rfl | rfl | rfl
    · exact smallSuffix21_111
    · exact smallSuffix21_21
    · exact smallSuffix21_3
  · rw [tinyWidth3] at hm
    omega

end LeanSF.QtKostka
