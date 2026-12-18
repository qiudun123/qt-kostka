module

public import Papers.QtKostka.WordsFor11111
public import Papers.QtKostka.WordsFor2111
public import Papers.QtKostka.WordsFor221
public import Papers.QtKostka.WordsFor311
public import Papers.QtKostka.WordsFor32
public import Papers.QtKostka.WordsFor41
public import Papers.QtKostka.WordsFor5
import Mathlib.Tactic.FinCases

/-!
# All partitions of size 5

Use the total and the decreasing padded rows to exclude any other partition.
Each admissible pair is checked on the entire word set.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exhaustive list of the partitions in degree 5. -/
theorem smallPartitions5 (ν : Nat.Partition 5) :
    ν = tinyShape11111 ∨
      ν = tinyShape2111 ∨
      ν = tinyShape221 ∨
      ν = shape311 ∨
      ν = shape32 ∨
      ν = shape41 ∨
      ν = shape5 := by
  let a := partitionPaddedRow ν
  have ht : a 0 + a 1 + a 2 + a 3 + a 4 = 5 := by
    have he := partitionRowPrefix_stable ν (partitionLength_le_degree ν)
    rw [partitionRowPrefix_succ ν 4,
      partitionRowPrefix_succ ν 3,
      partitionRowPrefix_succ ν 2,
      partitionRowPrefix_succ ν 1,
      partitionRowPrefix_succ ν 0,
      partitionRowPrefix_zero,zero_add] at he
    exact he
  have h1 : a 1 ≤ a 0 := partitionPaddedRow_antitone ν (by decide : 0 ≤ 1)
  have h2 : a 2 ≤ a 1 := partitionPaddedRow_antitone ν (by decide : 1 ≤ 2)
  have h3 : a 3 ≤ a 2 := partitionPaddedRow_antitone ν (by decide : 2 ≤ 3)
  have h4 : a 4 ≤ a 3 := partitionPaddedRow_antitone ν (by decide : 3 ≤ 4)
  have hk : shapeKey ν = toLex (fun i : Fin 5 => a i.val) := rfl
  have e0 : a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 ∨ a 0 = 4 ∨ a 0 = 5 := by omega
  rcases e0 with e0 | e0 | e0 | e0 | e0
  · left
    apply shapeKey_injective 5
    rw [hk,key_from_rows _ _ tinyRows11111]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · have e1 : a 1 = 1 ∨ a 1 = 2 := by omega
    rcases e1 with e1 | e1
    · right; left
      apply shapeKey_injective 5
      rw [hk,key_from_rows _ _ tinyRows2111]
      apply congrArg toLex
      funext j
      fin_cases j <;> simp <;> omega
    · right; right; left
      apply shapeKey_injective 5
      rw [hk,key_from_rows _ _ tinyRows221]
      apply congrArg toLex
      funext j
      fin_cases j <;> simp <;> omega
  · have e1 : a 1 = 1 ∨ a 1 = 2 := by omega
    rcases e1 with e1 | e1
    · right; right; right; left
      apply shapeKey_injective 5
      rw [hk,key_from_rows _ _ rows311]
      apply congrArg toLex
      funext j
      fin_cases j <;> simp <;> omega
    · right; right; right; right; left
      apply shapeKey_injective 5
      rw [hk,key_from_rows _ _ rows32]
      apply congrArg toLex
      funext j
      fin_cases j <;> simp <;> omega
  · right; right; right; right; right; left
    apply shapeKey_injective 5
    rw [hk,key_from_rows _ _ rows41]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · right; right; right; right; right; right
    apply shapeKey_injective 5
    rw [hk,key_from_rows _ _ rows5]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega

/-- Every diagram of width at most two in degree 5. -/
theorem suffixSize5 (lam μ : Nat.Partition 5) (hm : width μ ≤ 2) :
    oddWords lam μ = suffixWords lam := by
  rcases smallPartitions5 μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases smallPartitions5 lam with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact smallSuffix11111_11111
    · exact smallSuffix11111_2111
    · exact smallSuffix11111_221
    · exact smallSuffix11111_311
    · exact smallSuffix11111_32
    · exact smallSuffix11111_41
    · exact smallSuffix11111_5
  · rcases smallPartitions5 lam with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact smallSuffix2111_11111
    · exact smallSuffix2111_2111
    · exact smallSuffix2111_221
    · exact smallSuffix2111_311
    · exact smallSuffix2111_32
    · exact smallSuffix2111_41
    · exact smallSuffix2111_5
  · rcases smallPartitions5 lam with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact smallSuffix221_11111
    · exact smallSuffix221_2111
    · exact smallSuffix221_221
    · exact smallSuffix221_311
    · exact smallSuffix221_32
    · exact smallSuffix221_41
    · exact smallSuffix221_5
  · rw [tinyWidth311] at hm
    omega
  · rw [tinyWidth32] at hm
    omega
  · rw [tinyWidth41] at hm
    omega
  · rw [tinyWidth5] at hm
    omega

end LeanSF.QtKostka
