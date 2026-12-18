module

public import Papers.QtKostka.HookPlacements
import Mathlib.Tactic.FinCases

/-!
# The four upper columns in the witness

Construct the actual column indices with the admissibility proofs.
The four different sequences ensure that the family is a set.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Changing a content to the identical displayed list preserves admissibility. -/
theorem relabel_admissible (h : List.ofFn α = List.ofFn β) (e : Fin n → ℕ) :
    IsAdmissible β e ↔ IsAdmissible α e := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- The exponents 0110, 0200, 0210 and 1200. -/
def hookDigits : Fin 4 → Fin 4 → ℕ :=
  ![![0,1,1,0], ![0,2,0,0], ![0,2,1,0], ![1,2,0,0]]

/-- Initial column colors in the listed order. -/
def hookInitial (j : Fin 4) : Color 4 := colorOf 4 (![0,0,1,1] j)

/-- The displayed exponents are admissible with the actual conjugate content. -/
theorem hookDigits_admissible (j : Fin 4) :
    IsAdmissible (partitionRow shape31.conjugate) (hookDigits j) := by
  rw [relabel_admissible content211_rows, admissible211_iff]
  fin_cases j <;> decide

/-- A column of the table, before adding its initial color. -/
def hookExponent (j : Fin 4) : Admissible 4 (partitionRow shape31.conjugate) :=
  admissibleOf (rows_total _) (hookDigits_admissible j)

/-- The four colored columns of type U. -/
def hookColumn (j : Fin 4) : TableColumn shape31 := (.inr (hookExponent j),hookInitial j)

/-- The same column cannot occur at different indices. -/
theorem hookColumn_injective : Function.Injective hookColumn := by
  intro i j h
  have he := Sum.inr.inj (congrArg Prod.fst h)
  have hd : hookDigits i = hookDigits j := congrArg artinPowers (congrArg Subtype.val he)
  exact (by decide : ∀ a b, hookDigits a = hookDigits b → a = b) i j hd

/-- The witness is a set of columns, with no repetitions. -/
def hookWitness : Finset (TableColumn shape31) :=
  Finset.univ.map ⟨hookColumn,hookColumn_injective⟩

/-- The four costs and the complementary degree bound. -/
theorem hookColumn_cost (j : Fin 4) :
    columnCost (hookColumn j) = ![2,2,3,3] j ∧
      columnCost (hookColumn j) ≤ Nat.choose 4 2 - fillingDegree squareShape (hookOutput 0).val := by
  have hw : fillingDegree squareShape (hookOutput 0).val = 3 :=
    congrArg (fun v => v.2.2.1) (hookOutput_statistics 0)
  rw [hw]
  change exponentSum (hookDigits j) = _ ∧ exponentSum (hookDigits j) ≤ _
  fin_cases j <;> decide

/-- Distinctness in the only nonsingleton block of the U content. -/
theorem hookDigits_distinct (j : Fin 4) :
    BlockDistinct (partitionRow shape31.conjugate) (hookDigits j) := by
  rw [relabel_distinct content211_rows]
  suffices ∀ a i k, i ∈ labelBlock 4 content211 a → k ∈ labelBlock 4 content211 a →
      hookDigits j i = hookDigits j k → i = k from fun a i hi k hk => this a i k hi hk
  fin_cases j <;> decide

end LeanSF.QtKostka
