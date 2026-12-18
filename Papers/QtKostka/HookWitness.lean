module

public import Papers.QtKostka.HookCounts
import Mathlib.Tactic.FinCases

/-!
# The explicit parity witness of Section 2.2

All lines preceding the target are accounted for. The output row
has odd total, giving the designated column witness in Definition 2.9.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Earlier rows have both weak descents, and no other associated set occurs before 2111. -/
theorem hook_before_set (r : TableRow shape31) :
    RowBefore squareShape r (.inl (hookOutput 0),zeroColor 4) ↔
      lineSet squareShape r.1 = {0,1} := by
  rcases r with ⟨w | v,c⟩
  · refine iff_of_false (no_earlier_hookOutput w c) ?_
    obtain ⟨i,rfl⟩ := hookOutput_surjective w
    rw [lineSet, hookOutput_descents]
    fin_cases i <;> decide
  · rw [rowBefore_flag, hookOutput_descents]
    have h : lineSet (lam := shape31) squareShape (.inr v) ∈
        (descentDomain squareShape).powerset := by
      rw [Finset.mem_powerset]
      cases v <;> exact Finset.filter_subset _ _
    rw [squareSetOrder.1, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at h
    dsimp only
    rcases h with h | h | h | h <;> rw [h,descentKey_lt_iff] <;> decide

/-- The displayed set of columns has precisely the required parity on all relevant rows. -/
theorem hook_pattern : HasOddPattern squareShape (hookOutput 0) hookWitness := by
  constructor
  · rintro ⟨w | T | v,c⟩ hr
    · exact (no_earlier_hookOutput w c hr).elim
    · exact hookWitness_lower T c
    · obtain ⟨i,rfl⟩ := hookUpper_surjective v
      have hi := (hookUpper_before i c).mp hr
      exact hookWitness_upper ⟨i.val,hi⟩ c
  · rw [rowBit, hookOutput_sum]
    decide

/-- Oddness of 2111 certified by the four specific U columns of the manuscript. -/
theorem hook_2111_odd : OddFilling squareShape (hookOutput 0) := by
  refine ⟨hookWitness,?_,hook_pattern⟩
  intro C hC
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hC
  exact (hookColumn_cost j).2

end LeanSF.QtKostka
