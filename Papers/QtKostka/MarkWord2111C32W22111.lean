module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 22111 on diagram (2,1,1,1)

Content (3,2). Check the higher zero values and all 12 refinements
for the nonzero output. The polynomial has degree at most 7.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 22111. -/
def terms2111_32_22111 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],53158),
   (![0,0,0,1,0],233702),
   (![0,0,1,0,0],233702),
   (![0,0,1,1,0],198625),
   (![0,1,0,0,0],248355),
   (![1,0,0,0,0],248355),
   (![0,1,0,1,0],118646),
   (![0,1,1,0,0],118646),
   (![1,0,0,1,0],118646),
   (![1,0,1,0,0],118646),
   (![0,1,1,1,0],31563),
   (![1,0,1,1,0],31563),
   (![0,2,0,0,0],61118),
   (![2,0,0,0,0],61118),
   (![0,2,0,1,0],16634),
   (![0,2,1,0,0],16634),
   (![2,0,0,1,0],16634),
   (![2,0,1,0,0],16634),
   (![0,2,1,1,0],48972),
   (![2,0,1,1,0],48972),
   (![0,3,0,0,0],256351),
   (![3,0,0,0,0],256351),
   (![0,3,0,1,0],25673),
   (![0,3,1,0,0],25673),
   (![3,0,0,1,0],25673),
   (![3,0,1,0,0],25673),
   (![0,3,1,1,0],220757),
   (![3,0,1,1,0],220757),
   (![1,1,0,0,0],241923),
   (![1,1,0,1,0],50624),
   (![1,1,1,0,0],50624),
   (![1,1,1,1,0],231109),
   (![1,2,0,0,0],236963),
   (![2,1,0,0,0],236963),
   (![1,2,0,1,0],96826),
   (![1,2,1,0,0],96826),
   (![2,1,0,1,0],96826),
   (![2,1,1,0,0],96826),
   (![1,2,1,1,0],199284),
   (![2,1,1,1,0],199284),
   (![1,3,0,0,0],262005),
   (![3,1,0,0,0],262005),
   (![1,3,0,1,0],84564),
   (![1,3,1,0,0],84564),
   (![3,1,0,1,0],84564),
   (![3,1,1,0,0],84564),
   (![1,3,1,1,0],95557),
   (![3,1,1,1,0],95557),
   (![2,2,0,0,0],131112),
   (![2,2,0,1,0],98135),
   (![2,2,1,0,0],98135),
   (![3,3,0,1,0],50029),
   (![3,3,1,0,0],50029)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges2111_32_22111 : List (ExchangeRow 5) :=
  [(![3,4,0,1,2],![2,3,4,0,1],[0,5,110015,21584,0,140081,0,242615,0,0,140081,0,0,0,51669,48165]),
   (![4,3,0,1,2],![2,3,4,1,0],[0,0,0,0,0,0,0,0,0,0,0,140081,0,0,0,0]),
   (![3,4,0,2,1],![2,4,3,0,1],[0,192400,233102,251585,140081,0,30786,186989,140081,0,0,0,140081,0,51669,9713]),
   (![4,3,0,2,1],![2,4,3,1,0],[0,0,0,0,0,0,0,0,0,140081,0,0,0,0,0,0]),
   (![3,4,1,0,2],![3,2,4,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,3,1,0,2],![3,2,4,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,1,2,0],![4,2,3,0,1],[0,192404,140081,113519,140081,0,30786,235356,140081,0,0,0,140081,0,0,154866]),
   (![4,3,1,2,0],![4,2,3,1,0],[0,0,0,0,0,0,0,0,0,140081,0,0,0,0,0,0]),
   (![3,4,2,0,1],![3,4,2,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,118243]),
   (![4,3,2,0,1],![3,4,2,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,2,1,0],![4,3,2,0,1],[0,0,0,0,0,140081,0,0,0,0,140081,0,0,0,0,245318]),
   (![4,3,2,1,0],![4,3,2,1,0],[0,0,0,0,0,0,0,0,0,0,0,140081,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms2111_32_22111_valid : Packet (![2,2,1] : Fin 3 → ℕ) 7 terms2111_32_22111 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms2111_32_22111_higher :
    ∀ t ∈ entries221, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1)) ∧ i ∉ ({1} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,2,3,3,4] t.1) →
      ZeroRefinement (![2,2,1] : Fin 3 → ℕ) ![3,4,5,6,1] terms2111_32_22111 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges2111_32_22111_valid :
    ChecksRows ![3,4,5,6,1] terms2111_32_22111 [2,1,3] exchanges2111_32_22111 := by
  unfold ChecksRows
  decide

/-- The original test selects word 22111 on (2,1,1,1). -/
theorem marked2111_32_22111 : MarkedEntry tinyShape2111 tinyContent32 ![1,1,0,0,0] := by
  refine marked_of_table (A := exchanges2111_32_22111) tinyEdges2111 tinyLabels2111
    tinyContent32 tinyConj32 entries32_full entries32_positions
    entries221_full tinySort32 ![1,1,0,0,0] ![1,0,4,3,2]
    ?_ ?_ ?_ ?_ terms2111_32_22111_valid ?_ ?_ ?_ ?_ exchanges2111_32_22111_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] (![1,1,0,0,0] : Fin 5 → Fin 2)).1 =
        {1} := by decide
    rw [hd]
    exact terms2111_32_22111_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
