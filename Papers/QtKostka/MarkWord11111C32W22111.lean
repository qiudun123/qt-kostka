module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.SmallSort5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.TableFor32
import Mathlib.Tactic.FinCases

/-!
# Word 22111 on diagram (1,1,1,1,1)

Content (3,2). Check the higher zero values and all 12 refinements
for the nonzero output. The polynomial has degree at most 7.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Exponents and binary coefficient polynomials for word 22111. -/
def terms11111_32_22111 : List (OrbitTerm 5) :=
  [(![0,0,0,0,0],44949),
   (![0,0,0,1,0],26140),
   (![0,0,1,0,0],26140),
   (![0,0,1,1,0],252598),
   (![0,1,0,0,0],94845),
   (![1,0,0,0,0],94845),
   (![0,1,0,1,0],158523),
   (![0,1,1,0,0],158523),
   (![1,0,0,1,0],158523),
   (![1,0,1,0,0],158523),
   (![0,1,1,1,0],215750),
   (![1,0,1,1,0],215750),
   (![0,2,0,0,0],114252),
   (![2,0,0,0,0],114252),
   (![0,2,0,1,0],62713),
   (![0,2,1,0,0],62713),
   (![2,0,0,1,0],62713),
   (![2,0,1,0,0],62713),
   (![0,2,1,1,0],166350),
   (![2,0,1,1,0],166350),
   (![0,3,0,0,0],158466),
   (![3,0,0,0,0],158466),
   (![0,3,0,1,0],138005),
   (![0,3,1,0,0],138005),
   (![3,0,0,1,0],138005),
   (![3,0,1,0,0],138005),
   (![0,3,1,1,0],31173),
   (![3,0,1,1,0],31173),
   (![1,1,0,0,0],14821),
   (![1,1,0,1,0],81107),
   (![1,1,1,0,0],81107),
   (![1,1,1,1,0],23167),
   (![1,2,0,0,0],242981),
   (![2,1,0,0,0],242981),
   (![1,2,0,1,0],31834),
   (![1,2,1,0,0],31834),
   (![2,1,0,1,0],31834),
   (![2,1,1,0,0],31834),
   (![1,2,1,1,0],187062),
   (![2,1,1,1,0],187062),
   (![1,3,0,0,0],228054),
   (![3,1,0,0,0],228054),
   (![1,3,0,1,0],95695),
   (![1,3,1,0,0],95695),
   (![3,1,0,1,0],95695),
   (![3,1,1,0,0],95695),
   (![1,3,1,1,0],73457),
   (![3,1,1,1,0],73457),
   (![2,2,0,0,0],81799),
   (![2,2,0,1,0],84141),
   (![2,2,1,0,0],84141),
   (![2,2,1,1,0],73457),
   (![2,3,0,0,0],193290),
   (![3,2,0,0,0],193290),
   (![2,3,0,1,0],17973),
   (![2,3,1,0,0],17973),
   (![3,2,0,1,0],17973),
   (![3,2,1,0,0],17973),
   (![3,3,0,0,0],205587),
   (![3,3,0,1,0],237429),
   (![3,3,1,0,0],237429)]

/-- Refinements, inverse maps and proposed exchange values. -/
def exchanges11111_32_22111 : List (ExchangeRow 5) :=
  [(![3,4,0,1,2],![2,3,4,0,1],[0,1,0,56065,0,0,0,65665,0,0,0,0,0,0,0,32833]),
   (![4,3,0,1,2],![2,3,4,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,0,2,1],![2,4,3,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,3,0,2,1],![2,4,3,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,1,0,2],![3,2,4,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,3,1,0,2],![3,2,4,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,1,2,0],![4,2,3,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![4,3,1,2,0],![4,2,3,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,2,0,1],![3,4,2,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,109920]),
   (![4,3,2,0,1],![3,4,2,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
   (![3,4,2,1,0],![4,3,2,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49056]),
   (![4,3,2,1,0],![4,3,2,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]

/-- Block symmetry and degree bound for the upper polynomial. -/
theorem terms11111_32_22111_valid : Packet (![2,2,1] : Fin 3 → ℕ) 7 terms11111_32_22111 := by
  unfold Packet Internal
  decide

/-- All higher weak flags vanish on their listed representatives. -/
theorem terms11111_32_22111_higher :
    ∀ t ∈ entries221, (∃ i, (∀ j, j < i → (j ∈ ({1} : Finset (Fin 5)) ↔
        j ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1)) ∧ i ∉ ({1} : Finset (Fin 5)) ∧
          i ∈ tableWeak {0,1,2,3} ![1,2,3,4,4] t.1) →
      ZeroRefinement (![2,2,1] : Fin 3 → ℕ) ![1,2,3,4,5] terms11111_32_22111 t.1 t.2.2 := by
  unfold ZeroRefinement
  apply everyEntry
  decide

/-- Evaluation on every leaf and verification of every internal exchange. -/
theorem exchanges11111_32_22111_valid :
    ChecksRows ![1,2,3,4,5] terms11111_32_22111 [2,1,3] exchanges11111_32_22111 := by
  unfold ChecksRows
  decide

/-- The original test selects word 22111 on (1,1,1,1,1). -/
theorem marked11111_32_22111 : MarkedEntry tinyShape11111 tinyContent32 ![1,1,0,0,0] := by
  refine marked_of_table (A := exchanges11111_32_22111) tinyEdges11111 tinyLabels11111
    tinyContent32 tinyConj32 entries32_full entries32_positions
    entries221_full tinySort32 ![1,1,0,0,0] ![1,0,4,3,2]
    ?_ ?_ ?_ ?_ terms11111_32_22111_valid ?_ ?_ ?_ ?_ exchanges11111_32_22111_valid ?_
  · unfold HasContent
    decide
  · decide
  · apply everyEntry
    decide
  · decide
  · have hd : (tableStats {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] (![1,1,0,0,0] : Fin 5 → Fin 2)).1 =
        {1} := by decide
    rw [hd]
    exact terms11111_32_22111_higher
  · decide
  · apply everyEntry
    decide
  · decide
  · decide

end LeanSF.QtKostka
