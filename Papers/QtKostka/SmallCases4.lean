module

public import Papers.QtKostka.WordsFor1111
public import Papers.QtKostka.WordsFor211
public import Papers.QtKostka.WordsFor22
public import Papers.QtKostka.WordsFor31
public import Papers.QtKostka.WordsFor4
import Mathlib.Tactic.FinCases

/-!
# All partitions of size 4

Use the total and the decreasing padded rows to exclude any other partition.
Each admissible pair is checked on the entire word set.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exhaustive list of the partitions in degree 4. -/
theorem smallPartitions4 (ν : Nat.Partition 4) :
    ν = tinyShape1111 ∨
      ν = tinyShape211 ∨
      ν = squareShape ∨
      ν = shape31 ∨
      ν = tinyShape4 := by
  let a := partitionPaddedRow ν
  have ht : a 0 + a 1 + a 2 + a 3 = 4 := by
    have he := partitionRowPrefix_stable ν (partitionLength_le_degree ν)
    rw [partitionRowPrefix_succ ν 3,
      partitionRowPrefix_succ ν 2,
      partitionRowPrefix_succ ν 1,
      partitionRowPrefix_succ ν 0,
      partitionRowPrefix_zero,zero_add] at he
    exact he
  have h1 : a 1 ≤ a 0 := partitionPaddedRow_antitone ν (by decide : 0 ≤ 1)
  have h2 : a 2 ≤ a 1 := partitionPaddedRow_antitone ν (by decide : 1 ≤ 2)
  have h3 : a 3 ≤ a 2 := partitionPaddedRow_antitone ν (by decide : 2 ≤ 3)
  have hk : shapeKey ν = toLex (fun i : Fin 4 => a i.val) := rfl
  have e0 : a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 ∨ a 0 = 4 := by omega
  rcases e0 with e0 | e0 | e0 | e0
  · left
    apply shapeKey_injective 4
    rw [hk,key_from_rows _ _ tinyRows1111]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · have e1 : a 1 = 1 ∨ a 1 = 2 := by omega
    rcases e1 with e1 | e1
    · right; left
      apply shapeKey_injective 4
      rw [hk,key_from_rows _ _ tinyRows211]
      apply congrArg toLex
      funext j
      fin_cases j <;> simp <;> omega
    · right; right; left
      apply shapeKey_injective 4
      rw [hk,key_from_rows _ _ squareShape_rows]
      apply congrArg toLex
      funext j
      fin_cases j <;> simp <;> omega
  · right; right; right; left
    apply shapeKey_injective 4
    rw [hk,key_from_rows _ _ rows31]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega
  · right; right; right; right
    apply shapeKey_injective 4
    rw [hk,key_from_rows _ _ tinyRows4]
    apply congrArg toLex
    funext j
    fin_cases j <;> simp <;> omega

/-- Every diagram of width at most two in degree 4. -/
theorem suffixSize4 (lam μ : Nat.Partition 4) (hm : width μ ≤ 2) :
    oddWords lam μ = suffixWords lam := by
  rcases smallPartitions4 μ with rfl | rfl | rfl | rfl | rfl
  · rcases smallPartitions4 lam with rfl | rfl | rfl | rfl | rfl
    · exact smallSuffix1111_1111
    · exact smallSuffix1111_211
    · exact smallSuffix1111_22
    · exact smallSuffix1111_31
    · exact smallSuffix1111_4
  · rcases smallPartitions4 lam with rfl | rfl | rfl | rfl | rfl
    · exact smallSuffix211_1111
    · exact smallSuffix211_211
    · exact smallSuffix211_22
    · exact smallSuffix211_31
    · exact smallSuffix211_4
  · rcases smallPartitions4 lam with rfl | rfl | rfl | rfl | rfl
    · exact smallSuffix22_1111
    · exact smallSuffix22_211
    · exact smallSuffix22_22
    · exact smallSuffix22_31
    · exact smallSuffix22_4
  · rw [tinyWidth31] at hm
    omega
  · rw [tinyWidth4] at hm
    omega

end LeanSF.QtKostka
