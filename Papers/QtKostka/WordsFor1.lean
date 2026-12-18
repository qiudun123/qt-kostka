module

public import Papers.QtKostka.SmallEdges1
public import Papers.QtKostka.TableFor1
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (1) and diagram (1). -/
theorem smallSuffix1_1 : oddWords tinyShape1 tinyShape1 = suffixWords tinyShape1 := by
  apply suffix_eq_of_table (tinyWidth1.trans_le (by decide)) tinyEdges1
    tinyContent1 entries1_full [] [(∅,0)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
