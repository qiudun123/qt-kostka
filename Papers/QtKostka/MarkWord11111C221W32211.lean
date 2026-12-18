module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 32211 on diagram (1,1,1,1,1)

Content (2,2,1). Check the higher zero values and all 4 refinements
for the nonzero output. The polynomial has degree at most 4.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 32211. -/
def terms11111_221_32211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],78894),
   (![0,0,1,0,0],238727),
   (![0,1,0,0,0],238727),
   (![1,0,0,0,0],238727),
   (![0,0,2,0,0],174488),
   (![0,2,0,0,0],174488),
   (![2,0,0,0,0],174488),
   (![0,1,1,0,0],258221),
   (![1,0,1,0,0],258221),
   (![1,1,0,0,0],258221),
   (![0,1,2,0,0],175001),
   (![0,2,1,0,0],175001),
   (![1,0,2,0,0],175001),
   (![1,2,0,0,0],175001),
   (![2,0,1,0,0],175001),
   (![2,1,0,0,0],175001),
   (![0,2,2,0,0],93786),
   (![2,0,2,0,0],93786),
   (![2,2,0,0,0],93786),
   (![1,1,1,0,0],130901)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_221_32211 : List (ExchangeRow 5) :=
  [(![4,2,3,0,1],![3,4,1,2,0],[0,1,0,130817,0,0,0,196993,0,0,0,61560,0,0,0,229825]),
   (![4,3,2,0,1],![3,4,2,1,0],[0,0,0,0,0,41040,0,221616,0,0,0,61560,0,0,0,209304]),
   (![4,2,3,1,0],![4,3,1,2,0],[0,0,0,0,0,0,0,0,0,0,0,61560,0,0,0,0]),
   (![4,3,2,1,0],![4,3,2,1,0],[0,0,0,0,0,41040,0,57456,0,0,0,61560,0,0,0,53144])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_221_32211_valid : Packet (![3,2] : Fin 2 → ℕ) 4 terms11111_221_32211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_221_32211_higher :
    ∀ t ∈ entries32, (∃ i, (∀ j, j < i → (j ∈ ({0,2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({0,2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![3,2] : Fin 2 → ℕ) ![1,2,3,4,5] terms11111_221_32211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_221_32211_valid :
    ChecksRows ![1,2,3,4,5] terms11111_221_32211 [1,3,2] exchanges11111_221_32211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 32211 on (1,1,1,1,1). -/
theorem marked11111_221_32211 : MarkedEntry tinyShape11111 tinyContent221 ![2,1,1,0,0] := by
  refine marked_of_table (A := exchanges11111_221_32211) tinyEdges11111 tinyLabels11111
    tinyContent221 tinyConj221 entries221_full entries221_positions
    entries32_full tinySort221 ![2,1,1,0,0] ![0,2,1,4,3]
    ?_ ?_ ?_ ?_ terms11111_221_32211_valid ?_ ?_ ?_ ?_ exchanges11111_221_32211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![2,1,1,0,0] : Fin 5 → Fin 3)).1 =
        {0,2} := by decide
    rw [hd]
    exact terms11111_221_32211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
