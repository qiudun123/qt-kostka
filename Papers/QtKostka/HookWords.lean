module

public import Papers.QtKostka.DisplayedWords
import Mathlib.Tactic.FinCases

/-!
# The two alphabets for the four-box hook

The lower rows have the original column heights as content on U lines
and the usual row lengths as content on output lines. Indexing in Lean
begins at zero for letters and positions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The two parts of the output content. -/
def content31 : Fin 2 → ℕ := ![3,1]

/-- The hook word alphabet is obtained with no extra letters. -/
theorem content31_rows : List.ofFn content31 = List.ofFn (partitionRow shape31) := by
  rw [partitionRow_ofFn, rows31]
  rfl

/-- The three letter multiplicities for the upper columns and rows. -/
theorem content211_rows : List.ofFn content211 = List.ofFn (partitionRow shape31.conjugate) := by
  have hl : partitionLength shape31.conjugate = 3 :=
    (conjugate_length _).trans (width_of_rows _ _ _ rows31)
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, hl]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn, conjugateRow_count]
    simp only [(cells31 _).2]
    rw [List.length_ofFn] at hi
    have he : ∀ a : Fin 3, content211 a =
        ∑ j : Fin 4, if (![0,0,1,2] : Fin 4 → ℕ) j = a.val then 1 else 0 := by decide
    exact he ⟨i,hi⟩

/-- Positions of the unique 2, ordered from left to right in the reading word. -/
def hookWords : Fin 4 → Fin 4 → Fin 2 :=
  ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]

/-- All four words have the required multiplicities. -/
theorem hookWords_content (i : Fin 4) : HasContent content31 (hookWords i) := by
  unfold HasContent
  fin_cases i <;> decide

/-- The four actual O lines before choosing their colors. -/
def hookOutput (i : Fin 4) : OutputWord shape31 :=
  relabelContent 4 content31_rows ⟨hookWords i,hookWords_content i⟩

/-- The numeral at each position of the displayed output word. -/
theorem hookOutput_val (i j : Fin 4) :
    ((hookOutput i).val j).val = (hookWords i j).val :=
  relabelContent_apply content31_rows ⟨hookWords i,hookWords_content i⟩ j

/-- There are no other output words of this content. -/
theorem hookOutput_surjective : Function.Surjective hookOutput := by
  intro w
  obtain ⟨v,rfl⟩ := (relabelContent 4 content31_rows).surjective w
  have h := contentList_complete (n := 4) (α := content31)
    (by unfold IsWeakComposition; decide) (List.ofFn hookWords) (by
      intro u hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact hookWords_content i) (by decide) (by decide) v
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  exact ⟨i,congrArg (relabelContent 4 content31_rows) (Subtype.ext hi)⟩

end LeanSF.QtKostka
