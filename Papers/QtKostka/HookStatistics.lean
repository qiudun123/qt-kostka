module

public import Papers.QtKostka.HookWords
import Mathlib.Tactic.FinCases

/-!
# The four output rows and their weights

Keep the zero degree word in the enumeration. Its failure of the parity
test is a separate conclusion from the ordering of the rows.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ}

/-- Strict descents, attacking inversions, degrees, corrected inversions and major indices. -/
theorem hookOutput_statistics (i : Fin 4) :
    wordStatistics squareShape (hookOutput i).val =
      ![({0},1,3,0,1), ({1},1,2,1,1), (∅,1,1,1,0), (∅,0,0,0,0)] i := by
  rw [hookOutput, relabelContent_statistics, squareEdges.statistics]
  fin_cases i <;> decide

/-- The descent sets of the four output rows. -/
theorem hookOutput_descents (i : Fin 4) :
    descents squareShape (hookOutput i).val = ![{0},{1},∅,∅] i := by
  have h := congrArg Prod.fst (hookOutput_statistics i)
  fin_cases i <;> exact h

/-- A position list sorted with the specified tie rule is the actual position key. -/
theorem certifyPositionKey (w : Fin n → Fin k) (v : Fin n → Fin n)
    (h : ∀ i j, i < j → w (v j) < w (v i) ∨ w (v j) = w (v i) ∧ v j < v i) :
    positionKey (standardize w) = toLex v := by
  have hs : StrictMono (fun i => (standardize w (v i)).rev) :=
    fun i j hij => Fin.rev_lt_rev.mpr ((standardize_lt _ _ _).mpr (h _ _ hij))
  apply congrArg toLex
  funext i
  have hi := congrFun hs.eq_id i
  change Fin.rev (standardize w (v i)) = i at hi
  change (standardize w).symm i.rev = v i
  apply (standardize w).injective
  rw [Equiv.apply_symm_apply]
  exact (congrArg Fin.rev hi).symm.trans (Fin.rev_rev _)

/-- All position lists in the supplementary hook calculation, in decreasing letter and position order. -/
def hookPositions : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,3,2,1], ![1,3,2,0], ![2,3,1,0], ![3,2,1,0]]

/-- The displayed position lists agree with the computed standardizations. -/
theorem hookOutput_positions (i : Fin 4) :
    positionKey (standardize (hookOutput i).val) = toLex (hookPositions i) := by
  apply certifyPositionKey
  simp only [Fin.lt_def, Fin.ext_iff, hookOutput_val]
  fin_cases i <;> decide

/-- In particular the first entry of the position tuple already determines the order. -/
theorem hookPositions_lt {i j : Fin 4} (h : i < j) :
    toLex (hookPositions i) < toLex (hookPositions j) := by
  have he : ∀ a, hookPositions a 0 = a := by decide
  exact ⟨0, fun a ha => (Fin.not_lt_zero _ ha).elim, (he i).trans_lt (h.trans_eq (he j).symm)⟩

end LeanSF.QtKostka
