module

public import Papers.QtKostka.SquareContent
import Mathlib.Tactic.FinCases

/-!
# Order of the lines preceding 1221

In a single row no larger set of descents is possible. Compare the
reverse position lists on all six words and include every color.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Reverse positions of the two 2's followed by those of the two 1's. -/
def squarePositions : Fin 6 → Fin 4 → Fin 4 :=
  ![![1,0,3,2], ![2,0,3,1], ![2,1,3,0], ![3,0,2,1], ![3,1,2,0], ![3,2,1,0]]

/-- The actual position keys. -/
theorem enum22_positions (i : Fin 6) :
    positionKey (standardize (enum22 i).val) = toLex (squarePositions i) := by
  apply certifyPositionKey
  simp only [Fin.lt_def, Fin.ext_iff, enum22_val]
  fin_cases i <;> decide

/-- The six comparisons with the target, expressed by the two indices. -/
theorem squarePositions_before (i : Fin 6) :
    toLex (squarePositions i) < toLex (squarePositions 2) ↔ i = 0 ∨ i = 1 := by
  change (∃ j, (∀ k, k < j → squarePositions i k = squarePositions 2 k) ∧
    squarePositions i j < squarePositions 2 j) ↔ _
  fin_cases i <;> decide

/-- Only the output lines of 2211 and 2121 precede the first color of 1221. -/
theorem before_1221 (r : TableRow squareShape) :
    RowBefore (Nat.Partition.indiscrete 4) r (.inl (enum22 2),zeroColor 4) ↔
      r.1 = .inl (enum22 0) ∨ r.1 = .inl (enum22 1) := by
  rcases r with ⟨w | y,c⟩
  · obtain ⟨i,rfl⟩ := enum22.surjective w
    rw [rowBefore_output,oneRow_descents,oneRow_descents,enum22_positions,
      enum22_positions,squarePositions_before]
    simp [enum22.injective.eq_iff]
    intro h
    exact (lt_irrefl _ h).elim
  · rw [rowBefore_flag,oneRow_descents]
    have h : lineSet (lam := squareShape) (Nat.Partition.indiscrete 4) (.inr y) = ∅ := by
      cases y <;> simp [lineSet,weakDescents,oneRow_domain]
    rw [h]
    simp
    exact lt_irrefl _

end LeanSF.QtKostka
