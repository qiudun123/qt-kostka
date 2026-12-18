module

public import Papers.QtKostka.ForcedLast
import Mathlib.Tactic.FinCases

/-!
# The two intermediate exchange lists

The transposition is always the first term. The last two equal
entries in the first example come from separate choices, and both
survive the exchange in third position.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The first swap for the two rearrangements in Example 2.8.
The image of 2010 has two copies of the same pair in color 2. -/
theorem hook_first_0210 :
    exchangeOutputs 1 ( ![0,2,1,0], colorOf 4 1) =
      [( ![0,1,2,0], colorOf 4 2),( ![0,2,1,0], colorOf 4 1),( ![0,2,1,0], colorOf 4 2)] ∧
    exchangeOutputs 1 ( ![2,0,1,0], colorOf 4 1) =
      [( ![2,1,0,0], colorOf 4 2),( ![2,1,0,0], colorOf 4 1),( ![2,1,0,0], colorOf 4 2)] := by
  have h1 : exchangeInterval 1 (![0,2,1,0] : Fin 4 → ℕ) = {2} := by decide
  have h2 : exchangeInterval 1 (![2,0,1,0] : Fin 4 → ℕ) = {1} := by decide
  simp only [exchangeOutputs, h1, h2, Finset.toList_singleton]
  decide

/-- The two origins of the repeated 2100 term. -/
theorem hook_repeated_2100 :
    (![2,0,1,0] : Fin 4 → ℕ) ∘ positionSwap 1 = ![2,1,0,0] ∧
    exchangeExponent 1 (![2,0,1,0] : Fin 4 → ℕ) 1 = ![2,1,0,0] ∧
    nextColor (colorOf 4 1) = colorOf 4 2 := by decide

/-- The first swap for the last column, including the two omitted terms with prefix 11. -/
theorem hook_first_1200 :
    (exchangeOutputs 1 ( ![1,2,0,0], colorOf 4 1)).Perm
      [( ![1,0,2,0], colorOf 4 2),( ![1,1,1,0], colorOf 4 1),( ![1,1,1,0], colorOf 4 2),( ![1,2,0,0], colorOf 4 1),( ![1,2,0,0], colorOf 4 2)] ∧
    (exchangeOutputs 1 ( ![2,1,0,0], colorOf 4 1)).Perm
      [( ![2,0,1,0], colorOf 4 2),( ![2,1,0,0], colorOf 4 1),( ![2,1,0,0], colorOf 4 2)] := by
  constructor
  · exact (listedExchange_perm _ _).trans (List.Perm.of_eq (by decide))
  · exact (listedExchange_perm _ _).trans (List.Perm.of_eq (by decide))

/-- Neither color of the omitted prefix can survive the third-position operation. -/
theorem hook_discard_1110 :
    ∀ c : Color 4, (exchangeOutputs 2 ( ![1,1,1,0], c)).filter keepHook = [] := by
  have h : exchangeInterval 2 (![1,1,1,0] : Fin 4 → ℕ) = {1} := by decide
  simp only [exchangeOutputs, h, Finset.toList_singleton]
  decide

end LeanSF.QtKostka
