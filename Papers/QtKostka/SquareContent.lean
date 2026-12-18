module

public import Papers.QtKostka.Yamanouchi
import Mathlib.Tactic.FinCases

/-!
# Words with four boxes and content (2,2)

Certify the complete list with distinctness and the multinomial
formula, then compute using the one-row statistics.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Every word of content (2,2), with the example words placed first. -/
def words22 : Fin 6 → Fin 4 → Fin 2 :=
  ![![1,1,0,0],
    ![1,0,1,0],
    ![0,1,1,0],
    ![1,0,0,1],
    ![0,1,0,1],
    ![0,0,1,1]]

/-- The prescribed content of each displayed word. -/
theorem words22_content (i : Fin 6) :
    HasContent ![2,2] (words22 i) := by
  unfold HasContent
  fin_cases i <;> decide

/-- No repeated words in the listing. -/
theorem words22_inj (i j : Fin 6) :
    words22 i = words22 j → i = j := by
  revert j
  fin_cases i <;> decide

/-- The displayed content agrees with the rows of the partition. -/
theorem words22_rows : (List.ofFn (![2,2] : Fin 2 → ℕ)) = List.ofFn (partitionRow squareShape) := by
  rw [partitionRow_ofFn, squareShape_rows]
  rfl

/-- An exhaustive enumeration of the required content in the actual alphabet. -/
noncomputable def enum22 : Fin 6 ≃ OutputWord squareShape :=
  enumerateOutput _ words22_rows words22 words22_content words22_inj
    (by unfold IsWeakComposition; decide) (by decide)

/-- Numerical entries in the actual row word. -/
theorem enum22_val (i : Fin 6) (j : Fin 4) :
    ((enum22 i).val j).val = (words22 i j).val :=
  relabelContent_apply words22_rows ⟨words22 i,words22_content i⟩ j

/-- Only 2121 and 2211 pass all suffix tests. -/
theorem enum22_yamanouchi (i : Fin 6) :
    Yamanouchi (enum22 i).val ↔ i = 1 ∨ i = 0 := by
  rw [show Yamanouchi (enum22 i).val ↔ Yamanouchi (words22 i) from
    relabelContent_yamanouchi words22_rows ⟨words22 i,words22_content i⟩]
  unfold Yamanouchi
  fin_cases i <;> decide

/-- In output order the inversion numbers are 4,3,2,2,1,0. -/
theorem enum22_inv (i : Fin 6) :
    ordinaryInversions (enum22 i).val = ![4,3,2,2,1,0] i := by
  rw [show ordinaryInversions (enum22 i).val = ordinaryInversions (words22 i) from
    relabelContent_ordinary words22_rows ⟨words22 i,words22_content i⟩]
  fin_cases i <;> decide

/-- The degree is the ordinary inversion number. -/
theorem enum22_degree (i : Fin 6) :
    fillingDegree (Nat.Partition.indiscrete 4) (enum22 i).val = ![4,3,2,2,1,0] i :=
  (oneRow_statistics _).2.2.trans (enum22_inv i)

/-- The full list of Yamanouchi words for the counterexample. -/
theorem square_yamanouchi_iff (w : OutputWord squareShape) :
    Yamanouchi w.val ↔ w = enum22 1 ∨ w = enum22 0 := by
  obtain ⟨i,rfl⟩ := enum22.surjective w
  rw [enum22_yamanouchi,enum22.injective.eq_iff,enum22.injective.eq_iff]

end LeanSF.QtKostka
