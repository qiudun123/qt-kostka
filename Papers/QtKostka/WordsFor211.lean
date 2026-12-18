module

public import Papers.QtKostka.SmallEdges4
public import Papers.QtKostka.TableFor211
public import Papers.QtKostka.MarkWord1111C211W3121
public import Papers.QtKostka.MarkWord211C211W3121
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (2,1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (2,1,1) and diagram (1,1,1,1). -/
theorem smallSuffix1111_211 : oddWords tinyShape211 tinyShape1111 = suffixWords tinyShape211 := by
  apply suffix_eq_of_table (tinyWidth1111.trans_le (by decide)) tinyEdges1111
    tinyContent211 entries211_full [![2,0,1,0]] [({1,2},3),({0,1},5)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact marked1111_211_3121

/-- Set equality for content (2,1,1) and diagram (2,1,1). -/
theorem smallSuffix211_211 : oddWords tinyShape211 tinyShape211 = suffixWords tinyShape211 := by
  apply suffix_eq_of_table (tinyWidth211.trans_le (by decide)) tinyEdges211
    tinyContent211 entries211_full [![2,0,1,0]] [({1},3),({0,1},5)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact marked211_211_3121

/-- Set equality for content (2,1,1) and diagram (2,2). -/
theorem smallSuffix22_211 : oddWords tinyShape211 squareShape = suffixWords tinyShape211 := by
  apply suffix_eq_of_table (tinyWidth22.trans_le (by decide)) tinyEdges22
    tinyContent211 entries211_full [] [({1},3),({0},4),({0,1},5)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · simp

end LeanSF.QtKostka
