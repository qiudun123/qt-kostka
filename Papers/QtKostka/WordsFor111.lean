module

public import Papers.QtKostka.SmallEdges3
public import Papers.QtKostka.TableFor111
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (1,1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (1,1,1) and diagram (1,1,1). -/
theorem smallSuffix111_111 : oddWords tinyShape111 tinyShape111 = suffixWords tinyShape111 := by
  apply suffix_eq_of_table (tinyWidth111.trans_le (by decide)) tinyEdges111
    tinyContent111 entries111_full [] [({0,1},3)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (1,1,1) and diagram (2,1). -/
theorem smallSuffix21_111 : oddWords tinyShape111 tinyShape21 = suffixWords tinyShape111 := by
  apply suffix_eq_of_table (tinyWidth21.trans_le (by decide)) tinyEdges21
    tinyContent111 entries111_full [] [({0},3)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
