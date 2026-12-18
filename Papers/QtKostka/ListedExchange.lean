module

public import Papers.QtKostka.HookRearrangements
public import Papers.QtKostka.UpperEight
import Mathlib.Tactic.FinCases

/-!
# Exchange lists with the integer interval in increasing order

Taking interval choices in increasing order certifies a particular
presentation of the multiset. No duplicate terms are dropped.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- An explicit enumeration of the integer choices. -/
theorem intervalList_perm (a b : ℕ) :
    (Finset.Ioc a b).toList.Perm (List.range' (a+1) (b-a)) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) List.nodup_range').mpr
  intro j
  rw [Finset.mem_toList, Nat.Ioc_eq_range']
  rfl

/-- The original exchange, enumerating its integer parameter in numerical order. -/
def listedExchange (i : Fin (n-1)) (p : ColoredTerm n) : List (ColoredTerm n) :=
  let a := min (p.1 (smallLetter i)) (p.1 (largeLetter i))
  let b := max (p.1 (smallLetter i)) (p.1 (largeLetter i))
  (p.1 ∘ positionSwap i, nextColor p.2) ::
    (List.range' (a+1) (b-a)).flatMap (exchangeChoices i p)

/-- The list is a permutation of the actual exchange outputs. -/
theorem listedExchange_perm (i : Fin (n-1)) (p : ColoredTerm n) :
    (exchangeOutputs i p).Perm (listedExchange i p) := by
  rw [exchangeOutputs, exchangeInterval]
  exact List.Perm.cons _ (List.Perm.flatMap_right _ (intervalList_perm _ _))

/-- All terms after both swaps, still with repetitions. -/
def hookAfter (j : Fin 4) : List (ColoredTerm 4) :=
  ((hookStart j).flatMap (listedExchange 1)).flatMap (listedExchange 2)

/-- These are the column terms with exactly the multiplicities of the table. -/
theorem hookAfter_perm (j : Fin 4) : (columnTerms (hookColumn j)).Perm (hookAfter j) := by
  rw [hookColumn, columnTerms, upperTerms, hook_sorting.1, exchangePass, exchangePass,
    exchangePass, hookAfter]
  exact ((hookStart_perm j).flatMap (fun p _ => listedExchange_perm 1 p)).flatMap
    (fun p _ => listedExchange_perm 2 p)

/-- The discard rule for the first block of length three, stated as a Boolean test. -/
def keepHook (p : ColoredTerm 4) : Bool :=
  decide (p.1 0 ≠ p.1 1 ∧ p.1 0 ≠ p.1 2 ∧ p.1 1 ≠ p.1 2)

/-- The test is exactly distinctness for the partition, including the singleton last block. -/
theorem keepHook_iff (p : ColoredTerm 4) :
    keepHook p = true ↔ BlockDistinct (partitionRow shape31) p.1 := by
  rw [keepHook, decide_eq_true_eq, hookOutput_distinct]

/-- Surviving pairs after both exchanges and the actual repeated-digit discard. -/
theorem hook_kept (j : Fin 4) :
    ((columnTerms (hookColumn j)).filter keepHook).Perm ((hookAfter j).filter keepHook) :=
  (hookAfter_perm j).filter _

end LeanSF.QtKostka
