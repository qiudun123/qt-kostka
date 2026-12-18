module

public import Papers.QtKostka.DisplayedTableaux
import Mathlib.Tactic.FinCases

/-!
# The three standard tableaux of shape (3,1)

Fix the top cell. There is just one increasing way to fill the
bottom row with the remaining letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The three possible reading words, with upper entries 2, 3 and 4. -/
def hookTableauWord : Fin 3 → Fin 4 → Fin 4 :=
  ![![1,0,2,3], ![2,0,1,3], ![3,0,1,2]]

/-- The corresponding positions of the four letters. -/
def hookTableauPositions : Fin 3 → Fin 4 → Fin 4 :=
  ![![1,0,2,3], ![1,2,0,3], ![1,2,3,0]]

/-- The three genuine standard tableaux. -/
def hookTableau (i : Fin 3) : SYT shape31 :=
  displayedSYT shape31 _ _ cells31 (hookTableauWord i) (hookTableauPositions i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)

/-- A tableau with a given upper entry is uniquely determined. -/
theorem hookTableau_surjective : Function.Surjective hookTableau := by
  intro x
  have h12 : x.val 1 < x.val 2 := x.property.1
    (by rw [(cells31 _).1,(cells31 _).1]; decide) (by rw [(cells31 _).2,(cells31 _).2]; decide)
  have h23 : x.val 2 < x.val 3 := x.property.1
    (by rw [(cells31 _).1,(cells31 _).1]; decide) (by rw [(cells31 _).2,(cells31 _).2]; decide)
  have h10 : x.val 1 < x.val 0 := x.property.2
    (by rw [(cells31 _).1,(cells31 _).1]; decide) (by rw [(cells31 _).2,(cells31 _).2]; decide)
  have h02 := x.val.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h03 := x.val.injective.ne (by decide : (0 : Fin 4) ≠ 3)
  have h : (x.val 0).val = 1 ∨ (x.val 0).val = 2 ∨ (x.val 0).val = 3 := by omega
  rcases h with h | h | h
  · refine ⟨0,Subtype.ext (Equiv.ext ?_)⟩
    intro j
    change hookTableauWord 0 j = x.val j
    fin_cases j <;> apply Fin.ext <;> simp [hookTableauWord] <;> omega
  · refine ⟨1,Subtype.ext (Equiv.ext ?_)⟩
    intro j
    change hookTableauWord 1 j = x.val j
    fin_cases j <;> apply Fin.ext <;> simp [hookTableauWord] <;> omega
  · refine ⟨2,Subtype.ext (Equiv.ext ?_)⟩
    intro j
    change hookTableauWord 2 j = x.val j
    fin_cases j <;> apply Fin.ext <;> simp [hookTableauWord] <;> omega

/-- One tableau in each cocharge 1, 2 and 3. -/
theorem hookTableau_cocharge (i : Fin 3) : cocharge (hookTableau i) = 3 - i.val := by
  rw [cocharge, descentsOfPositions_eq]
  change descentWeight (n := 4) (descentsOfPositions (hookTableauPositions i)) = _
  fin_cases i <;> decide

end LeanSF.QtKostka
