module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor11111
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (1,1,1,1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (1,1,1,1,1) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_11111 : oddWords tinyShape11111 tinyShape11111 = suffixWords tinyShape11111 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent11111 entries11111_full [] [({0,1,2,3},10)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (1,1,1,1,1) and diagram (2,1,1,1). -/
theorem smallSuffix2111_11111 : oddWords tinyShape11111 tinyShape2111 = suffixWords tinyShape11111 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent11111 entries11111_full [] [({0,1,2},10)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (1,1,1,1,1) and diagram (2,2,1). -/
theorem smallSuffix221_11111 : oddWords tinyShape11111 tinyShape221 = suffixWords tinyShape11111 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent11111 entries11111_full [] [({0,1,2},10)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
