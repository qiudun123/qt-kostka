module

public import Papers.QtKostka.HookOrder
import Mathlib.Tactic.FinCases

/-!
# All twelve U lines and their associated sets

For the initial output word, only four U words can contribute to
the preceding rows. Enumerate all twelve before restricting by flags.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Words of content (2,1,1), the four relevant predecessors first. -/
def hookUpperWords : Fin 12 → Fin 4 → Fin 3 :=
  ![![0,2,0,1],
    ![1,2,0,0],
    ![2,0,1,0],
    ![2,1,0,0],
    ![0,2,1,0],
    ![0,0,1,2],
    ![0,0,2,1],
    ![0,1,0,2],
    ![0,1,2,0],
    ![1,0,0,2],
    ![1,0,2,0],
    ![2,0,0,1]]

/-- All twelve words have the prescribed content. -/
theorem hookUpper_content (i : Fin 12) : HasContent content211 (hookUpperWords i) := by
  unfold HasContent
  fin_cases i <;> decide

/-- The original U words with the actual conjugate row lengths. -/
def hookUpper (i : Fin 12) : UpperWord shape31 :=
  relabelContent 4 content211_rows ⟨hookUpperWords i,hookUpper_content i⟩

/-- Read the displayed word at any of the four positions. -/
theorem hookUpper_val (i : Fin 12) (j : Fin 4) :
    ((hookUpper i).val j).val = (hookUpperWords i j).val :=
  relabelContent_apply content211_rows ⟨hookUpperWords i,hookUpper_content i⟩ j

/-- There are no unlisted rows of type U. -/
theorem hookUpper_surjective : Function.Surjective hookUpper := by
  intro w
  obtain ⟨v,rfl⟩ := (relabelContent 4 content211_rows).surjective w
  have h := contentList_complete content211_total (List.ofFn hookUpperWords) (by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact hookUpper_content i) (by decide) (by decide) v
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  exact ⟨i,congrArg (relabelContent 4 content211_rows) (Subtype.ext hi)⟩

/-- The weak descent set is computed on the numerical entries without changing order. -/
theorem hookUpper_set (i : Fin 12) :
    weakDescents squareShape (hookUpper i).val =
      ![{0,1}, {0,1}, {0,1}, {0,1}, {1}, ∅, ∅, {0}, {1}, {0}, {1}, {0}] i := by
  ext j
  simp only [weakDescents, squareShape_domain, Finset.mem_filter, squareShape_lower, Fin.le_def,
    hookUpper_val]
  fin_cases i <;> fin_cases j <;> decide

/-- The only U predecessors of the target are precisely 1312, 2311, 3121 and 3211. -/
theorem hookUpper_before (i : Fin 12) (a : Color 4) :
    RowBefore (lam := shape31) squareShape (.inr (.inr (hookUpper i)),a)
        (.inl (hookOutput 0),zeroColor 4) ↔ i.val < 4 := by
  rw [rowBefore_flag, lineSet, hookOutput_descents, hookUpper_set, descentKey_lt_iff]
  fin_cases i <;> decide

/-- The three rows of Example 2.2, in order O, L, U. -/
theorem example_rowTypes :
    lineSet (lam := shape31) squareShape (.inl (hookOutput 1)) = {1} ∧
    lineSet (lam := shape31) squareShape (.inr (.inl squareT)) = {0} ∧
    lineSet (lam := shape31) squareShape (.inr (.inr (hookUpper 4))) = {1} := by
  refine ⟨hookOutput_descents 1,?_,hookUpper_set 4⟩
  change weakDescents squareShape squareT = _
  ext i
  simp only [weakDescents, squareShape_domain, Finset.mem_filter, squareShape_lower]
  fin_cases i <;> decide

end LeanSF.QtKostka
