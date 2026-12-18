module

public import Papers.QtKostka.HitCounts
import Mathlib.Tactic.FinCases

/-!
# The two placements and the U entries in Example 2.8

Compute the two assignments, then their colors and both cyclic hits.
The placement formula also works for the other lines of the witness.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The four U lines relevant to the example. -/
def witnessUpper (i : Fin 4) : TableLine shape31 :=
  .inr (.inr (hookUpper (i.castLE (by decide))))

/-- The two residues on an indicated line and column. -/
def upperPair (i j : Fin 4) : List (Color 4) :=
  (hookUpperMaps i).map fun g => squareResidue (hookInitial j) (hookDigits j ∘ g)

/-- The pair gives the actual residues, with any duplicates retained. -/
theorem upperPair_perm (i j : Fin 4) :
    (tableResidues squareShape (witnessUpper i) (hookColumn j)).Perm (upperPair i j) := by
  have h := (hookUpper_refinements i).residues (hookDigits_distinct j) squareShape (hookInitial j)
  simp only [placementColor_square] at h
  exact h

/-- On 1312 the placements of (0,2|1|0) are exactly 0021 and 2001. -/
theorem placements_1312 :
    placements (hookUpper 0) (hookDigits 2) =
      {(![0,0,2,1] : Fin 4 → ℕ), ![2,0,0,1]} := by
  have h := (hookUpper_refinements 0).placements_eq (hookDigits 2)
  apply h.trans
  decide

/-- Their individual residues are 4 and 2, respectively. -/
theorem colors_1312 :
    placementColor squareShape (hookInitial 2) ![0,0,2,1] = colorOf 4 4 ∧
    placementColor squareShape (hookInitial 2) ![2,0,0,1] = colorOf 4 2 ∧
    upperPair 0 2 = [colorOf 4 4, colorOf 4 2] := by
  rw [placementColor_square, placementColor_square]
  decide

/-- Every color of the row in Example 2.8. -/
theorem incidence_1312 (c : Color 4) :
    incidence shape31 squareShape (witnessUpper 0,c) (hookColumn 2) =
      if c.val ∈ ({2,4,5,7} : Finset ℕ) then 1 else 0 := by
  rw [incidence_of_residues (upperPair_perm 0 2), colors_1312.2.2]
  revert c
  decide

end LeanSF.QtKostka
