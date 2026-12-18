module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 22111 on diagram (2,2,1)

Content (3,2). Check the higher zero values and all 12 refinements
for the nonzero output. The polynomial has degree at most 7.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 22111. -/
def terms221_32_22111 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],261153),
   (![0,0,0,1,0],37383),
   (![0,0,1,0,0],37383),
   (![0,0,1,1,0],448),
   (![0,1,0,0,0],92846),
   (![1,0,0,0,0],92846),
   (![0,1,0,1,0],84023),
   (![0,1,1,0,0],84023),
   (![1,0,0,1,0],84023),
   (![1,0,1,0,0],84023),
   (![0,1,1,1,0],79150),
   (![1,0,1,1,0],79150),
   (![0,2,0,0,0],61233),
   (![2,0,0,0,0],61233),
   (![0,2,0,1,0],110382),
   (![0,2,1,0,0],110382),
   (![2,0,0,1,0],110382),
   (![2,0,1,0,0],110382),
   (![0,2,1,1,0],37652),
   (![2,0,1,1,0],37652),
   (![0,3,0,0,0],96403),
   (![3,0,0,0,0],96403),
   (![0,3,0,1,0],203673),
   (![0,3,1,0,0],203673),
   (![3,0,0,1,0],203673),
   (![3,0,1,0,0],203673),
   (![0,3,1,1,0],238853),
   (![3,0,1,1,0],238853),
   (![1,1,0,0,0],174513),
   (![1,1,0,1,0],60937),
   (![1,1,1,0,0],60937),
   (![1,1,1,1,0],159268),
   (![1,2,0,0,0],123843),
   (![2,1,0,0,0],123843),
   (![1,2,0,1,0],118169),
   (![1,2,1,0,0],118169),
   (![2,1,0,1,0],118169),
   (![2,1,1,0,0],118169),
   (![1,2,1,1,0],137454),
   (![2,1,1,1,0],137454),
   (![1,3,0,0,0],158452),
   (![3,1,0,0,0],158452),
   (![1,3,0,1,0],137185),
   (![1,3,1,0,0],137185),
   (![3,1,0,1,0],137185),
   (![3,1,1,0,0],137185),
   (![1,3,1,1,0],48504),
   (![3,1,1,1,0],48504),
   (![2,2,0,0,0],89741),
   (![2,2,1,1,0],181641),
   (![3,3,0,1,0],44317),
   (![3,3,1,0,0],44317)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges221_32_22111 : List (ExchangeRow 5) :=
  [(![3,4,0,1,2],![2,3,4,0,1],[0,52757,16944,198511,15857,0,222717,150563,15857,0,0,0,15857,0,89024,47021]),
   (![4,3,0,1,2],![2,3,4,1,0],[0,0,0,0,0,0,0,0,0,15857,0,0,0,0,0,0]),
   (![3,4,0,2,1],![2,4,3,0,1],[0,2,32705,65409,0,15857,0,178048,0,0,15857,0,0,0,89024,43768]),
   (![4,3,0,2,1],![2,4,3,1,0],[0,0,0,0,0,0,0,0,0,0,0,15857,0,0,0,0]),
   (![3,4,1,0,2],![3,2,4,0,1],[0,52758,15857,118574,15857,0,222717,218422,15857,0,0,0,15857,0,0,207948]),
   (![4,3,1,0,2],![3,2,4,1,0],[0,0,0,0,0,0,0,0,0,15857,0,0,0,0,0,0]),
   (![3,4,1,2,0],![4,2,3,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,117035]),
   (![4,3,1,2,0],![4,2,3,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,2,0,1],![3,4,2,0,1],[0,0,0,0,0,15857,0,0,0,0,15857,0,0,0,0,0]),
   (![4,3,2,0,1],![3,4,2,1,0],[0,0,0,0,0,0,0,0,0,0,0,15857,0,0,0,0]),
   (![3,4,2,1,0],![4,3,2,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,3,2,1,0],![4,3,2,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms221_32_22111_valid : Packet (![2,2,1] : Fin 3 → ℕ) 7 terms221_32_22111 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms221_32_22111_higher :
    ∀ t ∈ entries221, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1)) ∧ i ∉ ({1} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2} ![1,3,4,3,4] t.1) →
      ZeroRefinement (![2,2,1] : Fin 3 → ℕ) ![4,5,1,6,2] terms221_32_22111 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges221_32_22111_valid :
    ChecksRows ![4,5,1,6,2] terms221_32_22111 [2,1,3] exchanges221_32_22111 := by
  unfold ChecksRows
  decide

/-- The original test selects word 22111 on (2,2,1). -/
theorem marked221_32_22111 : MarkedEntry tinyShape221 tinyContent32 ![1,1,0,0,0] := by
  refine marked_of_table (A := exchanges221_32_22111) tinyEdges221 tinyLabels221
    tinyContent32 tinyConj32 entries32_full entries32_positions
    entries221_full tinySort32 ![1,1,0,0,0] ![1,0,4,3,2]
    ?_ ?_ ?_ ?_ terms221_32_22111_valid ?_ ?_ ?_ ?_ exchanges221_32_22111_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] (![1,1,0,0,0] : Fin 5 → Fin 2)).1 =
        {1} := by decide
    rw [hd]
    exact terms221_32_22111_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
