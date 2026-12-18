module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor5
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (5)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (5) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_5 : oddWords shape5 tinyShape11111 = suffixWords shape5 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent5 entries5_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (5) and diagram (2,1,1,1). -/
theorem smallSuffix2111_5 : oddWords shape5 tinyShape2111 = suffixWords shape5 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent5 entries5_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (5) and diagram (2,2,1). -/
theorem smallSuffix221_5 : oddWords shape5 tinyShape221 = suffixWords shape5 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent5 entries5_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
