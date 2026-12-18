module

public import Papers.QtKostka.HookColumns
import Mathlib.Tactic.FinCases

/-!
# Counting hits from a list of placement residues

Sums over a list are insensitive to its order and sensitive to every
repeated occurrence. This is the only change of representation used
in evaluating a line of the table.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The two ways that a single residue can contribute to the indicated color. -/
def colorHit (c b : Color n) : ℕ := if c = b ∨ c = shiftedColor b then 1 else 0

/-- Count hits by mapping and summing over the actual list. -/
theorem incidenceCount_list (bs : List (Color n)) (c : Color n) :
    incidenceCount bs c = (bs.map (colorHit c)).sum := by
  have h := List.map_ofFn (g := colorHit c) (f := bs.get)
  rw [List.ofFn_get] at h
  rw [h, List.sum_ofFn]
  rfl

/-- A reordering does not change the natural count. -/
theorem incidenceCount_perm {bs cs : List (Color n)} (h : bs.Perm cs) (c : Color n) :
    incidenceCount bs c = incidenceCount cs c := by
  rw [incidenceCount_list, incidenceCount_list]
  exact (h.map _).sum_eq

/-- Compute a single matrix entry using a certified list. -/
theorem incidence_of_residues {μ : Nat.Partition n} {r : TableLine lam}
    {C : TableColumn lam} {bs : List (Color n)}
    (h : (tableResidues μ r C).Perm bs) (c : Color n) :
    incidence lam μ (r,c) C = (bs.map (colorHit c)).sum :=
  (incidenceCount_perm h c).trans (incidenceCount_list bs c)

/-- A row sum for the four different columns in their original order. -/
theorem hookWitness_sum (r : TableRow shape31) :
    ∑ C ∈ hookWitness, incidence shape31 squareShape r C =
      ∑ j : Fin 4, incidence shape31 squareShape r (hookColumn j) := by
  rw [hookWitness, Finset.sum_map]
  rfl

/-- All L rows receive the empty placement list from the four selected columns. -/
theorem hookWitness_lower (T : StandardWord 4) (c : Color 4) :
    rowBit squareShape hookWitness (.inr (.inl T),c) = 0 := by
  have h (j : Fin 4) : incidence shape31 squareShape (.inr (.inl T),c) (hookColumn j) = 0 :=
    incidence_of_residues (bs := []) (by rw [hookColumn, tableResidues]) c
  rw [rowBit, hookWitness_sum]
  simp [h]

end LeanSF.QtKostka
