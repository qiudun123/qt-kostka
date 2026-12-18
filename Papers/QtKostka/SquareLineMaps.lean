module

public import Papers.QtKostka.SquareContent
import Mathlib.Tactic.FinCases

/-!
# The three relevant output lines of the square

List every bijective refinement on the two earlier lines and the
target line. This uses the actual blocks, independently of the color.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Indices 0,1,2 in the full list. -/
noncomputable def squareLine (i : Fin 3) : OutputWord squareShape := enum22 (i.castLE (by decide))

/-- The four bijections for each of the three words. -/
def squareLineMaps : Fin 3 → List (Fin 4 → Fin 4) :=
  ![[![2,3,0,1], ![3,2,0,1], ![2,3,1,0], ![3,2,1,0]],
    [![2,0,3,1], ![3,0,2,1], ![2,1,3,0], ![3,1,2,0]],
    [![0,2,3,1], ![0,3,2,1], ![1,2,3,0], ![1,3,2,0]]]

/-- Exhaustiveness and injectivity of the maps. -/
theorem squareLine_refinements (i : Fin 3) :
    ListsRefinements (squareLine i) (squareLineMaps i) := by
  change ListsRefinements (relabelContent 4 words22_rows
    ⟨words22 (i.castLE (by decide)),words22_content _⟩) _
  rw [relabel_lists]
  apply checkRefinements_four
  · fin_cases i <;> decide
  · intro g hg
    fin_cases i <;> simp [squareLineMaps] at hg <;>
      rcases hg with rfl | rfl | rfl | rfl <;> decide
  · have hb : ∀ a : Fin 2, labelBlock 4 ![2,2] a =
        ![({0,1} : Finset (Fin 4)), {2,3}] a := by decide
    intro x hx y hy z hz t ht
    fin_cases i <;> simp [hb,words22] at hx hy hz ht
    all_goals rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases hz with rfl | rfl <;> rcases ht with rfl | rfl <;> decide

/-- Cells of the four-box row. -/
theorem cells4 (i : Fin 4) :
    rowAt (Nat.Partition.indiscrete 4) i = ![0,0,0,0] i ∧
    colAt (Nat.Partition.indiscrete 4) i = ![0,1,2,3] i := by
  have h : (ofPartition (Nat.Partition.indiscrete 4)).rowLens = [4] := by
    rw [rowLens_ofPartition_eq_sort_parts,Nat.Partition.indiscrete_parts (by decide),
      Multiset.sort_singleton]
  exact certifyReading _ _ h ![0,0,0,0] ![0,1,2,3] (by decide) (by decide) (by decide) i

/-- The four labels for placement residues. -/
theorem row4_labels (i : Fin 4) :
    boxLabel (reading (Nat.Partition.indiscrete 4) i) = ![7,5,3,1] i := by
  have h : (ofPartition (Nat.Partition.indiscrete 4)).rowLens = [4] := by
    rw [rowLens_ofPartition_eq_sort_parts,Nat.Partition.indiscrete_parts (by decide),
      Multiset.sort_singleton]
  rw [boxLabel_at_position, width_of_rows _ _ _ h]
  simp only [(cells4 _).1, (cells4 _).2]
  fin_cases i <;> decide

/-- Residue computed from the four labels. -/
def row4Residue (z : Color 4) (p : Fin 4 → ℕ) : Color 4 :=
  colorOf 4 (z.val + (7*p 0 + 5*p 1 + 3*p 2 + 1*p 3))

/-- Exact conversion from placements. -/
theorem placementColor_row4 (z : Color 4) (p : Fin 4 → ℕ) :
    placementColor (Nat.Partition.indiscrete 4) z p = row4Residue z p := by
  rw [placementColor, Fin.sum_univ_four, row4_labels, row4_labels, row4_labels, row4_labels]
  rfl

end LeanSF.QtKostka
