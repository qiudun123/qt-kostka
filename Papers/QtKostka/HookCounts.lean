module

public import Papers.QtKostka.HookSix
import Mathlib.Tactic.FinCases

/-!
# Exact natural counts on the row 2111

Pass from the actual list of terms to its retained sublist and
replace each placement list by the certified six colors. Sum as
natural numbers before taking parity.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Discarding repeated exponents commutes with assembling the output residues. -/
theorem hook_filter_output (l : List (ColoredTerm 4)) :
    l.flatMap (outputResidues squareShape (hookOutput 0)) =
      (l.filter keepHook).flatMap
        (fun p => placementResidues squareShape (hookOutput 0) p.1 p.2) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, ih, List.filter_cons, outputResidues]
    by_cases hp : keepHook p = true
    · rw [ite_eq_left hp, ite_eq_left ((keepHook_iff p).mp hp), List.flatMap_cons]
    · rw [ite_eq_right hp, ite_eq_right (mt (keepHook_iff p).mpr hp), List.nil_append]

/-- The certified residue multiset is obtained by expanding each retained pair. -/
theorem hook_output_residues (j : Fin 4) :
    (tableResidues squareShape (.inl (hookOutput 0)) (hookColumn j)).Perm
      ((keptPairs j).flatMap fun p => hookSixColors p.2) := by
  rw [tableResidues, hook_filter_output]
  apply (keptPairs_perm j).flatMap
  intro p hp
  have he := (keepHook_iff p).mp (List.mem_filter.mp hp).2
  have h := hookOutput_refinements.residues he squareShape p.2
  simp only [placementColor_square] at h
  exact h.trans (keptPairs_six j p ((keptPairs_perm j).mem_iff.mp hp))

/-- Separate the contributions of terms, keeping all their multiplicities. -/
theorem sum_color_hits (l : List (ColoredTerm 4)) :
    ((l.flatMap (fun p => hookSixColors p.2)).map (colorHit (zeroColor 4))).sum =
      (l.map (fun p => ((hookSixColors p.2).map (colorHit (zeroColor 4))).sum)).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- All four table entries at the target, including 13 in Example 2.8 and 12 in Section 2.2. -/
theorem hookOutput_count (j : Fin 4) :
    incidence shape31 squareShape (.inl (hookOutput 0),zeroColor 4) (hookColumn j) =
      ![0,0,13,12] j := by
  rw [incidence_of_residues (hook_output_residues j), sum_color_hits]
  fin_cases j <;> decide

/-- The exact integer 25 from the four columns, without reduction modulo two. -/
theorem hookOutput_sum :
    ∑ C ∈ hookWitness, incidence shape31 squareShape (.inl (hookOutput 0),zeroColor 4) C =
      13 + 4 * (2 + 1) := by
  rw [hookWitness_sum, Fin.sum_univ_four]
  simp only [hookOutput_count]
  decide

end LeanSF.QtKostka
