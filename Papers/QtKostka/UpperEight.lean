module

public import Papers.QtKostka.UpperPair
import Mathlib.Tactic.FinCases

/-!
# All earlier U entries of the four-column selection

Concatenate the eight residues. Sorting and cancellation both occur
after this list has been formed, so equal colors are counted separately.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The eight residues in column order, two per column. -/
def upperEight (i : Fin 4) : List (Color 4) :=
  upperPair i 0 ++ upperPair i 1 ++ upperPair i 2 ++ upperPair i 3

/-- The ordered lists of residues in Section 2.2. -/
def sortedEight (i : Fin 4) : List ℕ :=
  ![[1,2,4,5,6,6,7,8], [0,0,1,1,4,4,6,6],
    [1,2,4,5,6,6,7,8], [1,1,3,3,4,4,6,6]] i

/-- Every displayed residue appears with its stated multiplicity. -/
theorem upperEight_perm (i : Fin 4) :
    (upperEight i).Perm ((sortedEight i).map (colorOf 4)) := by
  fin_cases i <;> decide

/-- Residues surviving the cancellation of equal pairs. -/
def survivingColors (i : Fin 4) : Finset (Color 4) :=
  if i = 0 ∨ i = 2 then ({1,4,7,2,5,8} : Finset ℕ).image (colorOf 4) else ∅

/-- The two triples are precisely the surviving colors and are stable under the shift. -/
theorem upperEight_cancel (i : Fin 4) (c : Color 4) :
    (upperEight i).count c % 2 = (if c ∈ survivingColors i then 1 else 0) ∧
    (shiftedColor c ∈ survivingColors i ↔ c ∈ survivingColors i) := by
  rw [(upperEight_perm i).count_eq]
  revert c
  fin_cases i <;> decide

/-- The exact sum of the four U entries as a sum over the eight residues. -/
theorem upperEight_count (i : Fin 4) (c : Color 4) :
    ∑ C ∈ hookWitness, incidence shape31 squareShape (witnessUpper i,c) C =
      incidenceCount ((sortedEight i).map (colorOf 4)) c := by
  rw [hookWitness_sum, Fin.sum_univ_four, ← incidenceCount_perm (upperEight_perm i)]
  simp only [incidence_of_residues (upperPair_perm i _), incidenceCount_list, upperEight,
    List.map_append, List.sum_append]

/-- The parity conclusion at all nine colors of all four lines. -/
theorem hookWitness_upper (i : Fin 4) (c : Color 4) :
    rowBit squareShape hookWitness (witnessUpper i,c) = 0 := by
  rw [rowBit, upperEight_count, incidenceCount_list]
  have he : (((sortedEight i).map (colorOf 4)).map (colorHit c)).sum % 2 = 0 := by
    revert c
    fin_cases i <;> decide
  rw [← ZMod.natCast_mod, he, Nat.cast_zero]

end LeanSF.QtKostka
