module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.TableFor22
public import Papers.QtKostka.MarkWord1111C22W2211
public import Papers.QtKostka.MarkWord211C22W2211
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (2,2)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (2,2) and diagram (1,1,1,1). -/
theorem smallSuffix1111_22 : oddWords squareShape tinyShape1111 = suffixWords squareShape := by
  apply suffix_eq_of_table (tinyWidth1111.trans_le (by decide)) tinyEdges1111
    tinyContent22 entries22_full [![1,1,0,0]] [({0,2},4)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact marked1111_22_2211

/-- Set equality for content (2,2) and diagram (2,1,1). -/
theorem smallSuffix211_22 : oddWords squareShape tinyShape211 = suffixWords squareShape := by
  apply suffix_eq_of_table (tinyWidth211.trans_le (by decide)) tinyEdges211
    tinyContent22 entries22_full [![1,1,0,0]] [({0},4)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact marked211_22_2211

/-- Set equality for content (2,2) and diagram (2,2). -/
theorem smallSuffix22_22 : oddWords squareShape squareShape = suffixWords squareShape := by
  apply suffix_eq_of_table (tinyWidth22.trans_le (by decide)) tinyEdges22
    tinyContent22 entries22_full [] [(∅,2),({0,1},4)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
