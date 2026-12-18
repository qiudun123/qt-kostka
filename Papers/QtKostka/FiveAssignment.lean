module

public import Papers.QtKostka.FiveTableaux
public import Papers.QtKostka.FiveDeletion
public import Papers.QtKostka.TableauFormula
import Mathlib.Tactic.FinCases

/-!
# Matching the two lists in Example 1.9

There are exactly two ranks, hence the lexicographic comparison
fixes the ranks of both tableaux. Use the actual assignment and
its two shifts to evaluate their summands in the tableau formula.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The common size of the two lists. -/
theorem length_five : (orderedDescents shape32 5 shape311).length = 2 := by
  rw [ordered_five]
  rfl

/-- The reading words determine both ranks. -/
theorem ranks_five :
    (tableauIndex shape32 5 shape311 firstAtFive).val = 0 ∧
    (tableauIndex shape32 5 shape311 secondAtFive).val = 1 := by
  have h := (tableauIndex_lt shape32 firstAtFive secondAtFive).mpr tableau_five_lt
  have hh := (tableauIndex shape32 5 shape311 secondAtFive).isLt
  have hh2 := hh.trans_eq length_five
  omega

/-- No further standard tableau has this cocharge. -/
theorem tableaux_five_complete (x : SYT shape311) :
    cocharge x = 5 ↔ x = fiveFirst ∨ x = fiveSecond := by
  constructor
  · intro h
    let y : TableauLevel shape311 5 := ⟨x,h⟩
    let e := tableauIndex shape32 5 shape311
    have hl := (e y).isLt
    have hl2 := hl.trans_eq length_five
    have hy : (e y).val = 0 ∨ (e y).val = 1 := by omega
    rcases hy with hy | hy
    · exact .inl (congrArg Subtype.val (e.injective (Fin.ext (hy.trans ranks_five.1.symm))))
    · exact .inr (congrArg Subtype.val (e.injective (Fin.ext (hy.trans ranks_five.2.symm))))
  · rintro (rfl | rfl)
    exacts [tableau_five_cocharge.1,tableau_five_cocharge.2]

/-- Example 1.9 with exactly the order specified in Definition 1.8. -/
theorem assigned_five :
    tableauD shape32 fiveFirst = {1} ∧ tableauD shape32 fiveSecond = {0} := by
  change tableauD shape32 firstAtFive.val = {1} ∧ tableauD shape32 secondAtFive.val = {0}
  rw [tableauD_level,tableauD_level]
  simp only [assignBy,List.get_eq_getElem,ranks_five.1,ranks_five.2,ordered_five]
  decide

/-- The shifts and the two major exponents. -/
theorem shifts_five :
    degreeShift shape32 (tableauD shape32 fiveFirst) = 2 ∧
    degreeShift shape32 (tableauD shape32 fiveSecond) = 4 ∧
    majorShift shape32 (tableauD shape32 fiveFirst) = 1 ∧
    majorShift shape32 (tableauD shape32 fiveSecond) = 1 := by
  simp only [assigned_five.1,assigned_five.2,degreeShift,majorShift,
    edges32.2.2.1,edges32.2.2.2.1,edges32.2.2.2.2]
  decide

/-- The actual two terms in the formula following Theorem 1.11. -/
theorem contributions_five :
    q ^ (cocharge fiveFirst - degreeShift shape32 (tableauD shape32 fiveFirst)) *
      t ^ majorShift shape32 (tableauD shape32 fiveFirst) = q ^ 3 * t ∧
    q ^ (cocharge fiveSecond - degreeShift shape32 (tableauD shape32 fiveSecond)) *
      t ^ majorShift shape32 (tableauD shape32 fiveSecond) = q * t := by
  rw [tableau_five_cocharge.1,tableau_five_cocharge.2,shifts_five.1,shifts_five.2.1,
    shifts_five.2.2.1,shifts_five.2.2.2]
  norm_num

end LeanSF.QtKostka
