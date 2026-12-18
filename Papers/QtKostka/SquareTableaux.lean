module

public import Papers.QtKostka.SquareContent
public import Papers.QtKostka.TableauFormula
import Mathlib.Tactic.FinCases

/-!
# The two tableaux of the square

The two middle labels are incomparable. Their order determines
all entries and gives the cocharges in the supplementary Yamanouchi comparison.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The square with rows 12 and 34, read top row first. -/
def squareFirst : SYT squareShape :=
  displayedSYT squareShape _ _ squareShape_cells ![2,3,0,1] ![2,3,0,1]
    (by decide) (by decide) (by decide) (by decide)

/-- The square with rows 13 and 24. -/
def squareSecond : SYT squareShape :=
  displayedSYT squareShape _ _ squareShape_cells ![1,3,0,2] ![2,0,3,1]
    (by decide) (by decide) (by decide) (by decide)

/-- Complete classification by the two middle labels. -/
theorem squareTableaux_cases (x : SYT squareShape) : x = squareFirst ∨ x = squareSecond := by
  have h01 : x.val 0 < x.val 1 := x.property.1
    (by rw [(squareShape_cells _).1,(squareShape_cells _).1]; decide)
    (by rw [(squareShape_cells _).2,(squareShape_cells _).2]; decide)
  have h23 : x.val 2 < x.val 3 := x.property.1
    (by rw [(squareShape_cells _).1,(squareShape_cells _).1]; decide)
    (by rw [(squareShape_cells _).2,(squareShape_cells _).2]; decide)
  have h20 : x.val 2 < x.val 0 := x.property.2
    (by rw [(squareShape_cells _).1,(squareShape_cells _).1]; decide)
    (by rw [(squareShape_cells _).2,(squareShape_cells _).2]; decide)
  have h31 : x.val 3 < x.val 1 := x.property.2
    (by rw [(squareShape_cells _).1,(squareShape_cells _).1]; decide)
    (by rw [(squareShape_cells _).2,(squareShape_cells _).2]; decide)
  rcases (x.val.injective.ne (by decide : (3 : Fin 4) ≠ 0)).lt_or_gt with h | h
  · left
    refine Subtype.ext (Equiv.ext ?_)
    intro j
    change x.val j = (![2,3,0,1] : Fin 4 → Fin 4) j
    fin_cases j <;> simp <;> omega
  · right
    refine Subtype.ext (Equiv.ext ?_)
    intro j
    change x.val j = (![1,3,0,2] : Fin 4 → Fin 4) j
    fin_cases j <;> simp <;> omega

/-- Cocharges 2 and 4. -/
theorem squareTableaux_cocharge : cocharge squareFirst = 2 ∧ cocharge squareSecond = 4 := by
  rw [cocharge,cocharge,descentsOfPositions_eq,descentsOfPositions_eq]
  change descentWeight (n := 4) (descentsOfPositions (![2,3,0,1] : Fin 4 → Fin 4)) = 2 ∧
    descentWeight (n := 4) (descentsOfPositions (![2,0,3,1] : Fin 4 → Fin 4)) = 4
  decide

/-- The full set of standard tableaux. -/
theorem squareTableaux_univ :
    (Finset.univ : Finset (SYT squareShape)) = {squareFirst,squareSecond} := by
  ext x
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact squareTableaux_cases x

/-- Distinct reading words give distinct summands in the two-element sum. -/
theorem squareTableaux_ne : squareFirst ≠ squareSecond := by
  intro h
  have e := squareTableaux_cocharge.1
  rw [h,squareTableaux_cocharge.2] at e
  contradiction

/-- No shifts can occur in the tableau formula for a single row. -/
theorem oneRow_tableauFormula (lam : Nat.Partition n) :
    modifiedKostka lam (Nat.Partition.indiscrete n) = ∑ x : SYT lam, q ^ cocharge x := by
  rw [(tableauFormula _ _ _).2]
  apply Finset.sum_congr rfl
  intro x _
  have h := tableauD_subset (Nat.Partition.indiscrete n) x
  rw [oneRow_domain,Finset.subset_empty] at h
  simp [h,degreeShift,majorShift]

/-- The actual modified Kostka coefficient in the supplementary Yamanouchi comparison. -/
theorem square_oneRow_kostka :
    modifiedKostka squareShape (Nat.Partition.indiscrete 4) = q ^ 2 + q ^ 4 := by
  rw [oneRow_tableauFormula,squareTableaux_univ,
    Finset.sum_pair squareTableaux_ne,squareTableaux_cocharge.1,squareTableaux_cocharge.2]

end LeanSF.QtKostka
