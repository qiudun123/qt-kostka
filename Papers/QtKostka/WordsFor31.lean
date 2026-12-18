module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.TableFor31
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (3,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (3,1) and diagram (1,1,1,1). -/
theorem smallSuffix1111_31 : oddWords shape31 tinyShape1111 = suffixWords shape31 := by
  apply suffix_eq_of_table (tinyWidth1111.trans_le (by decide)) tinyEdges1111
    tinyContent31 entries31_full [] [({2},1),({1},2),({0},3)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (3,1) and diagram (2,1,1). -/
theorem smallSuffix211_31 : oddWords shape31 tinyShape211 = suffixWords shape31 := by
  apply suffix_eq_of_table (tinyWidth211.trans_le (by decide)) tinyEdges211
    tinyContent31 entries31_full [] [(∅,1),({1},2),({0},3)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (3,1) and diagram (2,2). -/
theorem smallSuffix22_31 : oddWords shape31 squareShape = suffixWords shape31 := by
  apply suffix_eq_of_table (tinyWidth22.trans_le (by decide)) tinyEdges22
    tinyContent31 entries31_full [] [(∅,1),({1},2),({0},3)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
