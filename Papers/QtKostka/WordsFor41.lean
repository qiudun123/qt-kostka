module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor41
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (4,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (4,1) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_41 : oddWords shape41 tinyShape11111 = suffixWords shape41 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent41 entries41_full [] [({3},1),({2},2),({1},3),({0},4)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (4,1) and diagram (2,1,1,1). -/
theorem smallSuffix2111_41 : oddWords shape41 tinyShape2111 = suffixWords shape41 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent41 entries41_full [] [(∅,1),({2},2),({1},3),({0},4)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (4,1) and diagram (2,2,1). -/
theorem smallSuffix221_41 : oddWords shape41 tinyShape221 = suffixWords shape41 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent41 entries41_full [] [(∅,1),({2},2),({1},3),({0},4)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
