module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 31211 on diagram (2,1,1,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 31211. -/
def terms2111_311_31211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],122163),
   (![0,0,0,1,0],46415),
   (![0,0,1,0,0],172074),
   (![0,1,0,0,0],172074),
   (![1,0,0,0,0],172074),
   (![0,0,1,1,0],143342),
   (![0,1,0,1,0],143342),
   (![1,0,0,1,0],143342),
   (![0,0,2,1,0],171797),
   (![0,2,0,1,0],171797),
   (![2,0,0,1,0],171797),
   (![0,1,1,0,0],104766),
   (![1,0,1,0,0],104766),
   (![1,1,0,0,0],104766),
   (![0,1,2,1,0],55503),
   (![0,2,1,1,0],55503),
   (![1,0,2,1,0],55503),
   (![1,2,0,1,0],55503),
   (![2,0,1,1,0],55503),
   (![2,1,0,1,0],55503)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_311_31211 : List (ExchangeRow 5) :=
  [(![4,0,3,1,2],![1,3,4,2,0],[0,16952,166625,79570,4823,120109,39785,0,37376,212668,186883,166076,261633,138323,0,0,224257,0,243456,64759,224257,0,243456,261495,0,224257,0,70522,0,0,0,0]),
   (![4,0,3,2,1],![1,4,3,2,0],[0,170039,216347,236841,120109,4823,143506,0,186883,166076,37376,212668,112130,225618,0,0,224257,0,243456,261495,224257,0,243456,64759,0,224257,0,182779,0,0,0,0]),
   (![4,1,3,0,2],![3,1,4,2,0],[0,53301,137446,39785,4823,186883,39785,0,37376,212668,224257,224257,261633,138323,0,0,224257,0,243456,64759,224257,0,243456,120105,0,224257,0,70522,0,0,0,259038]),
   (![4,1,3,2,0],![4,1,3,2,0],[0,91706,45853,143506,120109,186883,143506,0,186883,166076,224257,224257,112130,225618,0,0,224257,0,243456,261495,224257,0,243456,120105,0,224257,0,182779,0,0,0,31777]),
   (![4,2,3,0,1],![3,4,1,2,0],[0,53298,53298,0,186883,4823,0,0,224257,224257,37376,212668,0,24418,0,120414,224257,0,243456,120105,224257,0,243456,64759,0,224257,65664,160211,0,0,65664,163707]),
   (![4,2,3,1,0],![4,3,1,2,0],[0,244787,244787,0,186883,120109,0,0,224257,224257,186883,166076,0,24418,0,55006,224257,0,243456,120105,224257,0,243456,261495,0,224257,65664,160211,0,0,65664,61444])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_311_31211_valid : Packet (![3,1,1] : Fin 3 → ℕ) 4 terms2111_311_31211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_311_31211_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![3,4,5,6,1] terms2111_311_31211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_311_31211_valid :
    ChecksRows ![3,4,5,6,1] terms2111_311_31211 [2,1,3,2] exchanges2111_311_31211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 31211 on (2,1,1,1). -/
theorem marked2111_311_31211 : MarkedEntry tinyShape2111 tinyContent311 ![2,0,1,0,0] := by
  refine marked_of_table (A := exchanges2111_311_31211) tinyEdges2111 tinyLabels2111
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![2,0,1,0,0] ![0,2,4,3,1]
    ?_ ?_ ?_ ?_ terms2111_311_31211_valid ?_ ?_ ?_ ?_ exchanges2111_311_31211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![2,0,1,0,0] : Fin 5 → Fin 3)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms2111_311_31211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
