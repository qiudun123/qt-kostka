module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor311
import Mathlib.Tactic.FinCases

/-!
# Word 31121 on diagram (2,2,1)

Content (3,1,1). Check the higher zero values and all 6 refinements
for the nonzero output. The polynomial has degree at most 5.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 31121. -/
def terms221_311_31121 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],117938),
   (![0,0,0,1,0],151365),
   (![0,0,1,0,0],206682),
   (![0,1,0,0,0],206682),
   (![1,0,0,0,0],206682),
   (![0,0,1,1,0],219290),
   (![0,1,0,1,0],219290),
   (![1,0,0,1,0],219290),
   (![0,0,2,0,0],81906),
   (![0,2,0,0,0],81906),
   (![2,0,0,0,0],81906),
   (![0,0,2,1,0],149727),
   (![0,2,0,1,0],149727),
   (![2,0,0,1,0],149727),
   (![0,1,1,0,0],245501),
   (![1,0,1,0,0],245501),
   (![1,1,0,0,0],245501),
   (![0,1,1,1,0],244775),
   (![1,0,1,1,0],244775),
   (![1,1,0,1,0],244775),
   (![0,1,2,0,0],161878),
   (![0,2,1,0,0],161878),
   (![1,0,2,0,0],161878),
   (![1,2,0,0,0],161878),
   (![2,0,1,0,0],161878),
   (![2,1,0,0,0],161878),
   (![0,1,2,1,0],184994),
   (![0,2,1,1,0],184994),
   (![1,0,2,1,0],184994),
   (![1,2,0,1,0],184994),
   (![2,0,1,1,0],184994),
   (![2,1,0,1,0],184994),
   (![0,2,2,0,0],11077),
   (![2,0,2,0,0],11077),
   (![2,2,0,0,0],11077),
   (![0,2,2,1,0],41226),
   (![2,0,2,1,0],41226),
   (![2,2,0,1,0],41226)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges221_311_31121 : List (ExchangeRow 5) :=
  [(![4,0,1,3,2],![1,2,4,3,0],[0,183722,26197,73014,26197,0,157525,0,0,152703,0,0,0,145919,0,0,0,0,0,65408,0,0,0,0,0,0,0,74752,0,0,0,0]),
   (![4,0,2,3,1],![1,4,2,3,0],[0,0,0,0,0,26197,0,0,0,0,0,152703,0,0,0,0,0,0,0,0,0,0,0,65408,0,0,0,0,0,0,0,0]),
   (![4,1,0,3,2],![2,1,4,3,0],[0,52395,157525,157525,26197,0,157525,0,0,152703,0,0,0,145919,0,0,0,0,0,65408,0,0,0,0,0,0,0,74752,0,0,0,0]),
   (![4,1,2,3,0],![4,1,2,3,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,2,0,3,1],![2,4,1,3,0],[0,131328,131328,0,0,26197,0,0,0,0,0,152703,0,188582,0,208915,0,0,0,0,0,0,0,65408,0,0,143511,259034,0,0,143511,162528]),
   (![4,2,1,3,0],![4,2,1,3,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,188582,0,101538,0,0,0,0,0,0,0,0,0,0,143511,259034,0,0,143511,76253])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms221_311_31121_valid : Packet (![3,1,1] : Fin 3 → ℕ) 5 terms221_311_31121 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms221_311_31121_higher :
    ∀ t ∈ entries311, (∃ i, (∀ j, j < i → (j ∈ ({0} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1)) ∧ i ∉ ({0} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1) →
      ZeroRefinement (![3,1,1] : Fin 3 → ℕ) ![4,5,1,6,2] terms221_311_31121 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges221_311_31121_valid :
    ChecksRows ![4,5,1,6,2] terms221_311_31121 [2,1,3,2] exchanges221_311_31121 := by
  unfold ChecksRows
  decide

/-- The original test selects word 31121 on (2,2,1). -/
theorem marked221_311_31121 : MarkedEntry tinyShape221 tinyContent311 ![2,0,0,1,0] := by
  refine marked_of_table (A := exchanges221_311_31121) tinyEdges221 tinyLabels221
    tinyContent311 tinyConj311 entries311_full entries311_positions
    entries311_full tinySort311 ![2,0,0,1,0] ![0,3,4,2,1]
    ?_ ?_ ?_ ?_ terms221_311_31121_valid ?_ ?_ ?_ ?_ exchanges221_311_31121_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] (![2,0,0,1,0] : Fin 5 → Fin 3)).1 =
        {0} := by decide
    rw [hd]
    exact terms221_311_31121_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
