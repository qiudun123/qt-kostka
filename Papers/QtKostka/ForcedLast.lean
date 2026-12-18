module

public import Papers.QtKostka.ListedExchange
import Mathlib.Tactic.FinCases

/-!
# The forced branch at position three of the hook example

The two inputs in the sentence following the first exchange have
different last pairs. The surviving integer is two for 1020 and
one for 2010. The colors and resulting sequences agree with the
subsequent total.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The two singleton choices after imposing a zero in the final position. -/
theorem hook_forced_last :
    (exchangeInterval 2 (![1,0,2,0] : Fin 4 → ℕ)).filter
        (fun j => exchangeExponent 2 ![1,0,2,0] j 3 = 0) = {2} ∧
    (exchangeInterval 2 (![2,0,1,0] : Fin 4 → ℕ)).filter
        (fun j => exchangeExponent 2 ![2,0,1,0] j 3 = 0) = {1} := by
  decide

/-- An excluded alternative for 2010, retained for compatibility. -/
def Printed2010 : Prop :=
  ∀ j ∈ exchangeInterval 2 (![2,0,1,0] : Fin 4 → ℕ),
    exchangeExponent 2 (![2,0,1,0] : Fin 4 → ℕ) j 3 = 0 → j = 2

/-- The index two is outside the interval for 2010. -/
theorem printed2010_false : ¬ Printed2010 ∧
    2 ∉ exchangeInterval 2 (![2,0,1,0] : Fin 4 → ℕ) := by
  constructor
  · intro h
    exact (by decide : (1 : ℕ) ≠ 2) (h 1 (by decide) (by decide))
  · decide

/-- The other two sequences admit only the transposition, which does not alter their digits. -/
theorem hook_last_equal (c : Color 4) :
    exchangeOutputs 2 ((![1,2,0,0] : Fin 4 → ℕ),c) = [(![1,2,0,0],nextColor c)] ∧
    exchangeOutputs 2 ((![2,1,0,0] : Fin 4 → ℕ),c) = [(![2,1,0,0],nextColor c)] := by
  have h (e : Fin 4 → ℕ) (he : e 2 = e 3) :
      exchangeOutputs 2 (e,c) = [(e,nextColor c)] := by
    have hi : exchangeInterval 2 e = ∅ := by
      change Finset.Ioc (min (e 2) (e 3)) (max (e 2) (e 3)) = ∅
      simp [he]
    have hf : e ∘ positionSwap 2 = e := by
      funext i
      change e (Equiv.swap (2 : Fin 4) 3 i) = e i
      fin_cases i
      exacts [rfl,rfl,he.symm,he]
    rw [exchangeOutputs, hi, Finset.toList_empty, List.flatMap_nil, hf]
  exact ⟨h _ rfl,h _ rfl⟩

end LeanSF.QtKostka
