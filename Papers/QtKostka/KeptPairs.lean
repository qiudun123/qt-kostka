module

public import Papers.QtKostka.HookFirstSwap
import Mathlib.Tactic.FinCases

/-!
# The retained pairs after the final exchange

The order within a sequence is immaterial, but repeated colors remain
as separate entries. The third column has nine pairs and the fourth
has eight. The first two columns contribute none.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The pairs of the 0210 column, with their multiplicities in encounter order. -/
def kept0210 : List (ColoredTerm 4) :=
  [( ![0,1,2,0], colorOf 4 2),
   ( ![0,1,2,0], colorOf 4 3),
   ( ![0,2,1,0], colorOf 4 1),
   ( ![0,2,1,0], colorOf 4 2),
   ( ![0,2,1,0], colorOf 4 2),
   ( ![0,2,1,0], colorOf 4 3),
   ( ![2,1,0,0], colorOf 4 3),
   ( ![2,1,0,0], colorOf 4 2),
   ( ![2,1,0,0], colorOf 4 3)]

/-- The pairs of the 1200 column. Each listed sequence occurs in both colors. -/
def kept1200 : List (ColoredTerm 4) :=
  [( ![1,0,2,0], colorOf 4 2),
   ( ![1,0,2,0], colorOf 4 3),
   ( ![1,2,0,0], colorOf 4 2),
   ( ![1,2,0,0], colorOf 4 3),
   ( ![2,0,1,0], colorOf 4 2),
   ( ![2,0,1,0], colorOf 4 3),
   ( ![2,1,0,0], colorOf 4 2),
   ( ![2,1,0,0], colorOf 4 3)]

/-- All four lists after the discard test. -/
def keptPairs : Fin 4 → List (ColoredTerm 4) := ![[],[],kept0210,kept1200]

/-- Evaluation of both exchanges, compared with the original term multiset. -/
theorem keptPairs_perm (j : Fin 4) :
    ((columnTerms (hookColumn j)).filter keepHook).Perm (keptPairs j) := by
  apply (hook_kept j).trans
  apply List.Perm.of_eq
  fin_cases j <;> decide

/-- Distinct initial entries and total at most three force an exact permutation
of 0, 1, 2 and a zero at position four. -/
theorem hook_three_digits (e : Fin 4 → ℕ) (h : BlockDistinct (partitionRow shape31) e)
    (ht : exponentSum e ≤ 3) :
    e 0 + e 1 + e 2 = 3 ∧ exponentSum e = 3 ∧ e 3 = 0 ∧
      ({e 0,e 1,e 2} : Finset ℕ) = {0,1,2} := by
  obtain ⟨ha,hb,hc⟩ := (hookOutput_distinct e).mp h
  rw [exponentSum, Fin.sum_univ_four] at ht ⊢
  refine ⟨by omega,by omega,by omega,?_⟩
  ext i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end LeanSF.QtKostka
