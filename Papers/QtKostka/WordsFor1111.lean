module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.TableFor1111
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (1,1,1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (1,1,1,1) and diagram (1,1,1,1). -/
theorem smallSuffix1111_1111 : oddWords tinyShape1111 tinyShape1111 = suffixWords tinyShape1111 := by
  apply suffix_eq_of_table (tinyWidth1111.trans_le (by decide)) tinyEdges1111
    tinyContent1111 entries1111_full [] [({0,1,2},6)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (1,1,1,1) and diagram (2,1,1). -/
theorem smallSuffix211_1111 : oddWords tinyShape1111 tinyShape211 = suffixWords tinyShape1111 := by
  apply suffix_eq_of_table (tinyWidth211.trans_le (by decide)) tinyEdges211
    tinyContent1111 entries1111_full [] [({0,1},6)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (1,1,1,1) and diagram (2,2). -/
theorem smallSuffix22_1111 : oddWords tinyShape1111 squareShape = suffixWords tinyShape1111 := by
  apply suffix_eq_of_table (tinyWidth22.trans_le (by decide)) tinyEdges22
    tinyContent1111 entries1111_full [] [({0,1},6)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
