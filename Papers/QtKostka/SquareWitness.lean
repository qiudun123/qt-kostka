module

public import Papers.QtKostka.SquareExchange
public import Papers.QtKostka.SquareLineMaps
public import Papers.QtKostka.SquareLineOrder
import Mathlib.Tactic.FinCases

/-!
# The row sums for the six-column certificate

Map each term through all four refinements. Compute the integer
sum over the six distinct columns before taking parity.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Discarding is equivalent to filtering the list of terms. -/
theorem square_filter_output (i : Fin 3) (l : List (ColoredTerm 4)) :
    l.flatMap (outputResidues (Nat.Partition.indiscrete 4) (squareLine i)) =
      (l.filter keepSquare).flatMap
        (fun p => placementResidues (Nat.Partition.indiscrete 4) (squareLine i) p.1 p.2) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, ih, List.filter_cons, outputResidues]
    by_cases hp : keepSquare p = true
    · rw [ite_eq_left hp, ite_eq_left ((keepSquare_iff p).mp hp), List.flatMap_cons]
    · rw [ite_eq_right hp, ite_eq_right (mt (keepSquare_iff p).mpr hp), List.nil_append]

/-- All colors from the retained terms, keeping their multiplicity. -/
def squareHitList (i : Fin 3) (j : Fin 6) : List (Color 4) :=
  (squareKept j).flatMap fun p =>
    (squareLineMaps i).map fun g => row4Residue p.2 (p.1 ∘ g)

/-- These are precisely the placement colors. -/
theorem squareHitList_perm (i : Fin 3) (j : Fin 6) :
    (tableResidues (Nat.Partition.indiscrete 4) (.inl (squareLine i)) (squareColumn j)).Perm
      (squareHitList i j) := by
  rw [tableResidues,square_filter_output,squareHitList]
  apply (squareKept_perm j).flatMap
  intro p hp
  have he := (keepSquare_iff p).mp (List.mem_filter.mp hp).2
  have h := (squareLine_refinements i).residues he (Nat.Partition.indiscrete 4) p.2
  simp only [placementColor_row4] at h
  exact h

/-- The complete hit counts before reduction. -/
def squareSums : Fin 3 → Fin 9 → ℕ :=
  ![![6,10,6,6,8,6,8,4,10], ![6,8,8,8,8,6,6,6,8], ![7,4,9,5,6,10,8,6,9]]

/-- A conversion to Fin 9 without changing any value. -/
def colorNine (c : Color 4) : Fin 9 := Fin.cast square_color_parameters.1 c

/-- The original sum over the set is computed by the listed maps. -/
theorem squareWitness_sum (i : Fin 3) (c : Color 4) :
    ∑ C ∈ squareWitness, incidence squareShape (Nat.Partition.indiscrete 4)
      (.inl (squareLine i),c) C = squareSums i (colorNine c) := by
  rw [squareWitness, Finset.sum_map]
  change ∑ j : Fin 6, incidence squareShape (Nat.Partition.indiscrete 4)
      (.inl (squareLine i),c) (squareColumn j) = _
  simp only [incidence_of_residues (squareHitList_perm i _)]
  revert c
  fin_cases i <;> decide

/-- The first two lines are even at every color, and the target has seven hits. -/
theorem squareWitness_pattern :
    HasOddPattern (Nat.Partition.indiscrete 4) (enum22 2) squareWitness := by
  constructor
  · rintro ⟨r,c⟩ h
    rw [before_1221] at h
    change r = _ ∨ r = _ at h
    rcases h with rfl | rfl
    · change rowBit _ _ (.inl (squareLine 0),c) = 0
      rw [rowBit,squareWitness_sum]
      revert c
      decide
    · change rowBit _ _ (.inl (squareLine 1),c) = 0
      rw [rowBit,squareWitness_sum]
      revert c
      decide
  · change rowBit _ _ (.inl (squareLine 2),zeroColor 4) = 1
    rw [rowBit,squareWitness_sum]
    decide

/-- The degree-two odd word proved directly from Definition 2.9. -/
theorem odd_1221 : OddFilling (Nat.Partition.indiscrete 4) (enum22 2) := by
  refine ⟨squareWitness,?_,squareWitness_pattern⟩
  intro C hC
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hC
  exact squareColumn_cost j

end LeanSF.QtKostka
