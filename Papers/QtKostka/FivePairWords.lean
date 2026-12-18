module

public import Papers.QtKostka.EnumerateOutput
import Mathlib.Tactic.FinCases

/-!
# Words with five boxes and content (3,2)

Certify the complete list with distinctness and the multinomial
formula, then compute using the verified coordinates of (3,2).
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Every word of content (3,2), with the example words placed first. -/
def words32 : Fin 10 → Fin 5 → Fin 2 :=
  ![![1,0,0,1,0],
    ![0,0,0,1,1],
    ![0,0,1,0,1],
    ![0,0,1,1,0],
    ![0,1,0,0,1],
    ![0,1,0,1,0],
    ![0,1,1,0,0],
    ![1,0,0,0,1],
    ![1,0,1,0,0],
    ![1,1,0,0,0]]

/-- The prescribed content of each displayed word. -/
theorem words32_content (i : Fin 10) :
    HasContent ![3,2] (words32 i) := by
  unfold HasContent
  fin_cases i <;> decide

/-- No repeated words in the listing. -/
theorem words32_inj (i j : Fin 10) :
    words32 i = words32 j → i = j := by
  revert j
  fin_cases i <;> decide

/-- The displayed content agrees with the rows of the partition. -/
theorem words32_rows : (List.ofFn (![3,2] : Fin 2 → ℕ)) = List.ofFn (partitionRow shape32) := by
  rw [partitionRow_ofFn, rows32]
  rfl

/-- An exhaustive enumeration of the required content in the actual alphabet. -/
noncomputable def enum32 : Fin 10 ≃ OutputWord shape32 :=
  enumerateOutput _ words32_rows words32 words32_content words32_inj
    (by unfold IsWeakComposition; decide) (by decide)

/-- Numerical entries in the actual row word. -/
theorem enum32_val (i : Fin 10) (j : Fin 5) :
    ((enum32 i).val j).val = (words32 i j).val :=
  relabelContent_apply words32_rows ⟨words32 i,words32_content i⟩ j

/-- The full statistics of each listed word are evaluated by the displayed diagram. -/
theorem enum32_stats (i : Fin 10) :
    wordStatistics shape32 (enum32 i).val =
      edgeStatistics 0 1 ![2,3,2,3,4] ![2,3,5,5,5] ![1,0,2,1,0] ![0,0,1,1,0] (words32 i) :=
  (relabelContent_statistics shape32 words32_rows ⟨words32 i,words32_content i⟩).trans
    (edges32.statistics _)

end LeanSF.QtKostka
