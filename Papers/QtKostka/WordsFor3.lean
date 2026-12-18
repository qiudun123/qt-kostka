module

public import Papers.QtKostka.SmallEdges3
public import Papers.QtKostka.TableFor3
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (3)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (3) and diagram (1,1,1). -/
theorem smallSuffix111_3 : oddWords tinyShape3 tinyShape111 = suffixWords tinyShape3 := by
  apply suffix_eq_of_table (tinyWidth111.trans_le (by decide)) tinyEdges111
    tinyContent3 entries3_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

/-- Set equality for content (3) and diagram (2,1). -/
theorem smallSuffix21_3 : oddWords tinyShape3 tinyShape21 = suffixWords tinyShape3 := by
  apply suffix_eq_of_table (tinyWidth21.trans_le (by decide)) tinyEdges21
    tinyContent3 entries3_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
