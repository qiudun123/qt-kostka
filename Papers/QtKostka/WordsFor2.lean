module

public import Papers.QtKostka.SmallEdges2
public import Papers.QtKostka.TableFor2
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (2)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (2) and diagram (1,1). -/
theorem smallSuffix11_2 : oddWords tinyShape2 tinyShape11 = suffixWords tinyShape2 := by
  apply suffix_eq_of_table (tinyWidth11.trans_le (by decide)) tinyEdges11
    tinyContent2 entries2_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (2) and diagram (2). -/
theorem smallSuffix2_2 : oddWords tinyShape2 tinyShape2 = suffixWords tinyShape2 := by
  apply suffix_eq_of_table (tinyWidth2.trans_le (by decide)) tinyEdges2
    tinyContent2 entries2_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
