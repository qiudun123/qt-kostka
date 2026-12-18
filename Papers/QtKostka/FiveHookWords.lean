module

public import Papers.QtKostka.EnumerateOutput
import Mathlib.Tactic.FinCases

/-!
# Words with five boxes and content (3,1,1)

Certify the complete list with distinctness and the multinomial
formula, then compute using the verified coordinates of (3,2).
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Every word of content (3,1,1), with the example words placed first. -/
def words311 : Fin 20 → Fin 5 → Fin 3 :=
  ![![1,0,0,2,0],
    ![2,0,0,1,0],
    ![0,2,1,0,0],
    ![1,2,0,0,0],
    ![0,0,0,1,2],
    ![0,0,0,2,1],
    ![0,0,1,0,2],
    ![0,0,1,2,0],
    ![0,0,2,0,1],
    ![0,0,2,1,0],
    ![0,1,0,0,2],
    ![0,1,0,2,0],
    ![0,1,2,0,0],
    ![0,2,0,0,1],
    ![0,2,0,1,0],
    ![1,0,0,0,2],
    ![1,0,2,0,0],
    ![2,0,0,0,1],
    ![2,0,1,0,0],
    ![2,1,0,0,0]]

/-- The prescribed content of each displayed word. -/
theorem words311_content (i : Fin 20) :
    HasContent ![3,1,1] (words311 i) := by
  unfold HasContent
  fin_cases i <;> decide

/-- No repeated words in the listing. -/
theorem words311_inj (i j : Fin 20) :
    words311 i = words311 j → i = j := by
  revert j
  fin_cases i <;> decide

/-- The displayed content agrees with the rows of the partition. -/
theorem words311_rows : (List.ofFn (![3,1,1] : Fin 3 → ℕ)) = List.ofFn (partitionRow shape311) := by
  rw [partitionRow_ofFn, rows311]
  rfl

/-- An exhaustive enumeration of the required content in the actual alphabet. -/
noncomputable def enum311 : Fin 20 ≃ OutputWord shape311 :=
  enumerateOutput _ words311_rows words311 words311_content words311_inj
    (by unfold IsWeakComposition; decide) (by decide)

/-- Numerical entries in the actual row word. -/
theorem enum311_val (i : Fin 20) (j : Fin 5) :
    ((enum311 i).val j).val = (words311 i j).val :=
  relabelContent_apply words311_rows ⟨words311 i,words311_content i⟩ j

/-- The full statistics of each listed word are evaluated by the displayed diagram. -/
theorem enum311_stats (i : Fin 20) :
    wordStatistics shape32 (enum311 i).val =
      edgeStatistics 0 1 ![2,3,2,3,4] ![2,3,5,5,5] ![1,0,2,1,0] ![0,0,1,1,0] (words311 i) :=
  (relabelContent_statistics shape32 words311_rows ⟨words311 i,words311_content i⟩).trans
    (edges32.statistics _)

end LeanSF.QtKostka
