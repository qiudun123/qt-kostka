module

public import Papers.QtKostka.FiveOneWords
public import Papers.QtKostka.FiveTwoWords
public import Papers.QtKostka.FivePairWords
public import Papers.QtKostka.FiveHookWords
import Mathlib.Tactic.FinCases

/-!
# The four degree-five words in Example 1.7

The equivalences with the full word spaces prove exhaustiveness.
Take the degree and descent projections of the same tuple so that
multiplicities refer to the actual words in the example.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The exact degree-five test on content (5). -/
theorem degreeFive_5 (i : Fin 1) :
    fillingDegree shape32 (enum5 i).val = 5 ↔ i ∈ (∅ : Finset (Fin 1)) := by
  change (wordStatistics shape32 (enum5 i).val).2.2.1 = 5 ↔ _
  rw [enum5_stats]
  fin_cases i
  decide

/-- The exact degree-five test on content (3,2). -/
theorem degreeFive_32 (i : Fin 10) :
    fillingDegree shape32 (enum32 i).val = 5 ↔ i ∈ ({0} : Finset (Fin 10)) := by
  change (wordStatistics shape32 (enum32 i).val).2.2.1 = 5 ↔ _
  rw [enum32_stats]
  fin_cases i <;> decide

/-- The exact degree-five test on content (4,1). -/
theorem degreeFive_41 (i : Fin 5) :
    fillingDegree shape32 (enum41 i).val = 5 ↔ i ∈ (∅ : Finset (Fin 5)) := by
  change (wordStatistics shape32 (enum41 i).val).2.2.1 = 5 ↔ _
  rw [enum41_stats]
  fin_cases i <;> decide

/-- The exact degree-five test on content (3,1,1). -/
theorem degreeFive_311 (i : Fin 20) :
    fillingDegree shape32 (enum311 i).val = 5 ↔ i ∈ ({0,1,2} : Finset (Fin 20)) := by
  change (wordStatistics shape32 (enum311 i).val).2.2.1 = 5 ↔ _
  rw [enum311_stats]
  fin_cases i <;> decide

/-- The descent set, attack count, degree and HHL exponents for 21121. -/
theorem statistics_21121 :
    wordStatistics shape32 (enum32 0).val = ({0},2,5,1,1) := by
  rw [enum32_stats]
  decide

/-- The descent set, attack count, degree and HHL exponents for 21131. -/
theorem statistics_21131 :
    wordStatistics shape32 (enum311 0).val = ({0},2,5,1,1) := by
  rw [enum311_stats]
  decide

/-- The descent set, attack count, degree and HHL exponents for 31121. -/
theorem statistics_31121 :
    wordStatistics shape32 (enum311 1).val = ({0},2,5,1,1) := by
  rw [enum311_stats]
  decide

/-- The descent set, attack count, degree and HHL exponents for 13211. -/
theorem statistics_13211 :
    wordStatistics shape32 (enum311 2).val = ({1},3,5,3,1) := by
  rw [enum311_stats]
  decide


end LeanSF.QtKostka
