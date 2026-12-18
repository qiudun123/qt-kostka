module

public import Papers.QtKostka.EnumerateOutput
import Mathlib.Tactic.FinCases

/-!
# Words with five boxes and content (4,1)

Certify the complete list with distinctness and the multinomial
formula, then compute using the verified coordinates of (3,2).
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Every word of content (4,1), with the example words placed first. -/
def words41 : Fin 5 → Fin 5 → Fin 2 :=
  ![![0,0,0,0,1],
    ![0,0,0,1,0],
    ![0,0,1,0,0],
    ![0,1,0,0,0],
    ![1,0,0,0,0]]

/-- The prescribed content of each displayed word. -/
theorem words41_content (i : Fin 5) :
    HasContent ![4,1] (words41 i) := by
  unfold HasContent
  fin_cases i <;> decide

/-- No repeated words in the listing. -/
theorem words41_inj (i j : Fin 5) :
    words41 i = words41 j → i = j := by
  revert j
  fin_cases i <;> decide

/-- The displayed content agrees with the rows of the partition. -/
theorem words41_rows : (List.ofFn (![4,1] : Fin 2 → ℕ)) = List.ofFn (partitionRow shape41) := by
  rw [partitionRow_ofFn, rows41]
  rfl

/-- An exhaustive enumeration of the required content in the actual alphabet. -/
noncomputable def enum41 : Fin 5 ≃ OutputWord shape41 :=
  enumerateOutput _ words41_rows words41 words41_content words41_inj
    (by unfold IsWeakComposition; decide) (by decide)

/-- Numerical entries in the actual row word. -/
theorem enum41_val (i : Fin 5) (j : Fin 5) :
    ((enum41 i).val j).val = (words41 i j).val :=
  relabelContent_apply words41_rows ⟨words41 i,words41_content i⟩ j

/-- The full statistics of each listed word are evaluated by the displayed diagram. -/
theorem enum41_stats (i : Fin 5) :
    wordStatistics shape32 (enum41 i).val =
      edgeStatistics 0 1 ![2,3,2,3,4] ![2,3,5,5,5] ![1,0,2,1,0] ![0,0,1,1,0] (words41 i) :=
  (relabelContent_statistics shape32 words41_rows ⟨words41 i,words41_content i⟩).trans
    (edges32.statistics _)

end LeanSF.QtKostka
