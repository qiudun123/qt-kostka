module

public import Papers.QtKostka.SmallEdges2
public import Papers.QtKostka.TableFor11
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (1,1) and diagram (1,1). -/
theorem smallSuffix11_11 : oddWords tinyShape11 tinyShape11 = suffixWords tinyShape11 := by
  apply suffix_eq_of_table (tinyWidth11.trans_le (by decide)) tinyEdges11
    tinyContent11 entries11_full [] [({0},1)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (1,1) and diagram (2). -/
theorem smallSuffix2_11 : oddWords tinyShape11 tinyShape2 = suffixWords tinyShape11 := by
  apply suffix_eq_of_table (tinyWidth2.trans_le (by decide)) tinyEdges2
    tinyContent11 entries11_full [] [(∅,1)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
