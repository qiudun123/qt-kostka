module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 12211 on diagram (1,1,1,1,1)

Content (3,2). Check the higher zero values and all 12 refinements
for the nonzero output. The polynomial has degree at most 8.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 12211. -/
def terms11111_32_12211 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],8077),
   (![0,0,0,1,0],164529),
   (![0,0,1,0,0],164529),
   (![0,0,1,1,0],53270),
   (![0,1,0,0,0],140798),
   (![1,0,0,0,0],140798),
   (![0,1,0,1,0],214335),
   (![0,1,1,0,0],214335),
   (![1,0,0,1,0],214335),
   (![1,0,1,0,0],214335),
   (![0,1,1,1,0],256359),
   (![1,0,1,1,0],256359),
   (![0,2,0,0,0],261410),
   (![2,0,0,0,0],261410),
   (![0,2,0,1,0],98084),
   (![0,2,1,0,0],98084),
   (![2,0,0,1,0],98084),
   (![2,0,1,0,0],98084),
   (![0,2,1,1,0],143076),
   (![2,0,1,1,0],143076),
   (![0,3,0,0,0],101825),
   (![3,0,0,0,0],101825),
   (![0,3,0,1,0],45560),
   (![0,3,1,0,0],45560),
   (![3,0,0,1,0],45560),
   (![3,0,1,0,0],45560),
   (![0,3,1,1,0],5695),
   (![3,0,1,1,0],5695),
   (![1,1,0,0,0],138639),
   (![1,1,0,1,0],246385),
   (![1,1,1,0,0],246385),
   (![1,1,1,1,0],63502),
   (![1,2,0,0,0],253605),
   (![2,1,0,0,0],253605),
   (![1,2,0,1,0],195220),
   (![1,2,1,0,0],195220),
   (![2,1,0,1,0],195220),
   (![2,1,1,0,0],195220),
   (![1,2,1,1,0],155218),
   (![2,1,1,1,0],155218),
   (![1,3,0,0,0],130678),
   (![3,1,0,0,0],130678),
   (![1,3,0,1,0],212558),
   (![1,3,1,0,0],212558),
   (![3,1,0,1,0],212558),
   (![3,1,1,0,0],212558),
   (![1,3,1,1,0],222793),
   (![3,1,1,1,0],222793),
   (![2,2,0,0,0],115458),
   (![2,2,0,1,0],80096),
   (![2,2,1,0,0],80096),
   (![2,2,1,1,0],10012),
   (![2,3,0,0,0],74350),
   (![3,2,0,0,0],74350),
   (![2,3,0,1,0],206285),
   (![2,3,1,0,0],206285),
   (![3,2,0,1,0],206285),
   (![3,2,1,0,0],206285),
   (![2,3,1,1,0],189945),
   (![3,2,1,1,0],189945),
   (![3,3,0,0,0],245891),
   (![3,3,0,1,0],129232),
   (![3,3,1,0,0],129232),
   (![3,3,1,1,0],16154)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_32_12211 : List (ExchangeRow 5) :=
  [(![0,3,4,1,2],![0,3,4,1,2],[0,186881,93440,37377,93440,0,224256,0,93440,0,0,0,93440,0,0,0]),
   (![0,4,3,1,2],![0,3,4,2,1],[0,0,0,0,0,0,0,0,0,93440,0,0,0,0,0,0]),
   (![0,3,4,2,1],![0,4,3,1,2],[0,0,0,0,0,93440,0,0,0,0,93440,0,0,0,0,0]),
   (![0,4,3,2,1],![0,4,3,2,1],[0,0,0,0,0,0,0,0,0,0,0,93440,0,0,0,0]),
   (![1,3,4,0,2],![3,0,4,1,2],[0,29183,247551,224256,93440,0,224256,0,93440,0,0,0,93440,0,0,0]),
   (![1,4,3,0,2],![3,0,4,2,1],[0,0,0,0,0,0,0,0,0,93440,0,0,0,0,0,0]),
   (![1,3,4,2,0],![4,0,3,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![1,4,3,2,0],![4,0,3,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![2,3,4,0,1],![3,4,0,1,2],[0,175103,175103,0,0,93440,0,0,0,0,93440,0,0,0,0,0]),
   (![2,4,3,0,1],![3,4,0,2,1],[0,0,0,0,0,0,0,0,0,0,0,93440,0,0,0,0]),
   (![2,3,4,1,0],![4,3,0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![2,4,3,1,0],![4,3,0,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_32_12211_valid : Packet (![2,2,1] : Fin 3 → ℕ) 8 terms11111_32_12211 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_32_12211_higher :
    ∀ t ∈ entries221, (∃ i, (∀ j, j < i → (j ∈ ({2} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({2} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![2,2,1] : Fin 3 → ℕ) ![1,2,3,4,5] terms11111_32_12211 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_32_12211_valid :
    ChecksRows ![1,2,3,4,5] terms11111_32_12211 [2,1,3] exchanges11111_32_12211 := by
  unfold ChecksRows
  decide

/-- The original test selects word 12211 on (1,1,1,1,1). -/
theorem marked11111_32_12211 : MarkedEntry tinyShape11111 tinyContent32 ![0,1,1,0,0] := by
  refine marked_of_table (A := exchanges11111_32_12211) tinyEdges11111 tinyLabels11111
    tinyContent32 tinyConj32 entries32_full entries32_positions
    entries221_full tinySort32 ![0,1,1,0,0] ![2,1,4,3,0]
    ?_ ?_ ?_ ?_ terms11111_32_12211_valid ?_ ?_ ?_ ?_ exchanges11111_32_12211_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![0,1,1,0,0] : Fin 5 → Fin 2)).1 =
        {2} := by decide
    rw [hd]
    exact terms11111_32_12211_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
