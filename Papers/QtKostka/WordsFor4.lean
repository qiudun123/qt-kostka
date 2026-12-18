module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.TableFor4
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (4)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (4) and diagram (1,1,1,1). -/
theorem smallSuffix1111_4 : oddWords tinyShape4 tinyShape1111 = suffixWords tinyShape4 := by
  apply suffix_eq_of_table (tinyWidth1111.trans_le (by decide)) tinyEdges1111
    tinyContent4 entries4_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (4) and diagram (2,1,1). -/
theorem smallSuffix211_4 : oddWords tinyShape4 tinyShape211 = suffixWords tinyShape4 := by
  apply suffix_eq_of_table (tinyWidth211.trans_le (by decide)) tinyEdges211
    tinyContent4 entries4_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (4) and diagram (2,2). -/
theorem smallSuffix22_4 : oddWords tinyShape4 squareShape = suffixWords tinyShape4 := by
  apply suffix_eq_of_table (tinyWidth22.trans_le (by decide)) tinyEdges22
    tinyContent4 entries4_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
