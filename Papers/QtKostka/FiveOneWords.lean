module

public import Papers.QtKostka.EnumerateOutput
import Mathlib.Tactic.FinCases

/-!
# Words with five boxes and content (5)

Certify the complete list with distinctness and the multinomial
formula, then compute using the verified coordinates of (3,2).
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Every word of content (5), with the example words placed first. -/
def words5 : Fin 1 → Fin 5 → Fin 1 :=
  ![![0,0,0,0,0]]

/-- The prescribed content of each displayed word. -/
theorem words5_content (i : Fin 1) :
    HasContent ![5] (words5 i) := by
  unfold HasContent
  fin_cases i
  decide

/-- No repeated words in the listing. -/
theorem words5_inj (i j : Fin 1) :
    words5 i = words5 j → i = j := by
  revert j
  fin_cases i
  decide

/-- The displayed content agrees with the rows of the partition. -/
theorem words5_rows : (List.ofFn (![5] : Fin 1 → ℕ)) = List.ofFn (partitionRow shape5) := by
  rw [partitionRow_ofFn, rows5]
  rfl

/-- An exhaustive enumeration of the required content in the actual alphabet. -/
noncomputable def enum5 : Fin 1 ≃ OutputWord shape5 :=
  enumerateOutput _ words5_rows words5 words5_content words5_inj
    (by unfold IsWeakComposition; decide) (by decide)

/-- Numerical entries in the actual row word. -/
theorem enum5_val (i : Fin 1) (j : Fin 5) :
    ((enum5 i).val j).val = (words5 i j).val :=
  relabelContent_apply words5_rows ⟨words5 i,words5_content i⟩ j

/-- The full statistics of each listed word are evaluated by the displayed diagram. -/
theorem enum5_stats (i : Fin 1) :
    wordStatistics shape32 (enum5 i).val =
      edgeStatistics 0 1 ![2,3,2,3,4] ![2,3,5,5,5] ![1,0,2,1,0] ![0,0,1,1,0] (words5 i) :=
  (relabelContent_statistics shape32 words5_rows ⟨words5 i,words5_content i⟩).trans
    (edges32.statistics _)

end LeanSF.QtKostka
