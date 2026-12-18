module

public import Papers.QtKostka.SquareSorting
import Mathlib.Tactic.FinCases

/-!
# The six-column certificate for 1221

Five lower columns and one upper column have distinct pairs
of sequences and colors. Check each admissibility condition and cost.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Finite test including monotonicity inside every block. -/
theorem check_admissible (e : Fin n → ℕ)
    (h : ∀ a, (∀ i j, i ∈ labelBlock n α a → j ∈ labelBlock n α a → i ≤ j → e i ≤ e j) ∧
      ∀ i, i ∈ labelBlock n α a → e i ≤ n - blockEnd α a) :
    IsAdmissible α e :=
  fun a => ⟨fun i hi j hj => (h a).1 i j hi hj,(h a).2⟩

/-- Two lower exponents and one upper exponent. -/
def squareDigits : Fin 3 → Fin 4 → ℕ :=
  ![![1,0,1,0], ![2,0,1,0], ![2,2,0,0]]

/-- The two lower exponents. -/
def squareLow (j : Fin 2) : Admissible 4 (onesContent 4) :=
  admissibleOf (by unfold IsWeakComposition onesContent; decide)
    (e := squareDigits j.castSucc) (by apply check_admissible; fin_cases j <;> decide)

/-- The upper exponent uses the conjugate content. -/
def squareHigh : Admissible 4 (partitionRow squareShape.conjugate) :=
  admissibleOf (rows_total _) (e := squareDigits 2) (by
    rw [relabel_admissible conj22_rows]
    apply check_admissible
    decide)

/-- Five lower columns with colors 0,1,2,1,3 and one upper column with color 2. -/
def squareColumn : Fin 6 → TableColumn squareShape :=
  ![(.inl (squareLow 0), colorOf 4 0), (.inl (squareLow 0), colorOf 4 1),
    (.inl (squareLow 0), colorOf 4 2), (.inl (squareLow 1), colorOf 4 1),
    (.inl (squareLow 1), colorOf 4 3), (.inr squareHigh, colorOf 4 2)]

/-- A distinguishing pair for each column. -/
def squareColumnKey (C : TableColumn squareShape) : ℕ × ℕ :=
  (Sum.elim (fun e => artinPowers e.val 0 + artinPowers e.val 1)
    (fun e => artinPowers e.val 0 + artinPowers e.val 1) C.1,C.2.val)

/-- All selected columns are distinct. -/
theorem squareColumn_injective : Function.Injective squareColumn := by
  have h (j : Fin 6) : squareColumnKey (squareColumn j) =
      ![(1,0),(1,1),(1,2),(2,1),(2,3),(4,2)] j := by fin_cases j <;> rfl
  intro i j he
  have hx := congrArg squareColumnKey he
  rw [h,h] at hx
  revert hx
  fin_cases i <;> fin_cases j <;> decide

/-- The actual witness set. -/
def squareWitness : Finset (TableColumn squareShape) :=
  Finset.univ.map ⟨squareColumn,squareColumn_injective⟩

/-- All costs lie within the complementary budget, including the three columns at equality. -/
theorem squareColumn_cost (j : Fin 6) :
    columnCost (squareColumn j) ≤ Nat.choose 4 2 -
      fillingDegree (Nat.Partition.indiscrete 4) (enum22 2).val := by
  rw [enum22_degree]
  fin_cases j <;> decide

end LeanSF.QtKostka
