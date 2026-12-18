module

public import Papers.QtKostka.EarlierFive
import Mathlib.Tactic.FinCases

/-!
# The standard tableaux in Example 1.9

Use explicit permutations and their inverses to check the reading
words, the descent sets and both cocharges.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The first tableau, with reading word 43125. -/
def fiveFirst : SYT shape311 :=
  displayedSYT shape311 _ _ cells311 ![3,2,0,1,4] ![2,3,1,0,4]
    (by decide) (by decide) (by decide) (by decide)

/-- The second tableau, with reading word 52134. -/
def fiveSecond : SYT shape311 :=
  displayedSYT shape311 _ _ cells311 ![4,1,0,2,3] ![2,1,3,4,0]
    (by decide) (by decide) (by decide) (by decide)

/-- The first differing entry already puts 43125 before 52134. -/
theorem tableau_five_lt : tableauKey fiveFirst < tableauKey fiveSecond :=
  ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,(by decide : (3 : Fin 5) < 4)⟩

/-- The ordinary descents of the two tableaux. -/
theorem tableau_five_des :
    tableauDes fiveFirst = {1,2} ∧ tableauDes fiveSecond = {0,3} := by
  rw [descentsOfPositions_eq,descentsOfPositions_eq]
  change descentsOfPositions (![2,3,1,0,4] : Fin 5 → Fin 5) = {1,2} ∧
    descentsOfPositions (![2,1,3,4,0] : Fin 5 → Fin 5) = {0,3}
  decide

/-- The two cocharge sums are 3+2 and 4+1. -/
theorem tableau_five_cocharge : cocharge fiveFirst = 5 ∧ cocharge fiveSecond = 5 := by
  rw [cocharge,cocharge,tableau_five_des.1,tableau_five_des.2]
  decide

/-- First entry of the tableau list. -/
def firstAtFive : TableauLevel shape311 5 := ⟨fiveFirst,tableau_five_cocharge.1⟩

/-- Second entry of the tableau list. -/
def secondAtFive : TableauLevel shape311 5 := ⟨fiveSecond,tableau_five_cocharge.2⟩

end LeanSF.QtKostka
