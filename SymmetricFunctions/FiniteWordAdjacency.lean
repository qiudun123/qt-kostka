module

public import Mathlib.Order.Fin.Basic

/-! Adjacent positions and local monotonicity tests for every finite word length, including zero. -/

@[expose] public section

namespace LeanSF.FiniteWordAdjacency

variable {n : ℕ}

def left (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩
def right (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

theorem left_lt_right (i : Fin (n - 1)) : left i < right i := by
  change i.val < i.val + 1
  omega

theorem strictMono_iff_adjacent {α : Type*} [Preorder α] (w : Fin n → α) :
    StrictMono w ↔ ∀ i : Fin (n - 1), w (left i) < w (right i) := by
  cases n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _ i
      exact Fin.elim0 i
  | succ n => exact Fin.strictMono_iff_lt_succ

theorem monotone_iff_adjacent {α : Type*} [Preorder α] (w : Fin n → α) :
    Monotone w ↔ ∀ i : Fin (n - 1), w (left i) ≤ w (right i) := by
  cases n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _ i
      exact Fin.elim0 i
  | succ n => exact Fin.monotone_iff_le_succ

end LeanSF.FiniteWordAdjacency
