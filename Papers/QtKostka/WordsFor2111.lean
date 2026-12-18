module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor2111
public import Papers.QtKostka.MarkWord11111C2111W43121
public import Papers.QtKostka.MarkWord11111C2111W41321
public import Papers.QtKostka.MarkWord2111C2111W43121
public import Papers.QtKostka.MarkWord2111C2111W41321
public import Papers.QtKostka.MarkWord221C2111W41321
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (2,1,1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (2,1,1,1) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_2111 : oddWords tinyShape2111 tinyShape11111 = suffixWords tinyShape2111 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent2111 entries2111_full [![3,2,0,1,0],![3,0,2,1,0]] [({1,2,3},6),({0,1,2},9)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact marked11111_2111_43121
    · exact marked11111_2111_41321

/-- Set equality for content (2,1,1,1) and diagram (2,1,1,1). -/
theorem smallSuffix2111_2111 : oddWords tinyShape2111 tinyShape2111 = suffixWords tinyShape2111 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent2111 entries2111_full [![3,2,0,1,0],![3,0,2,1,0]] [({1,2},6),({0,1,2},9)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact marked2111_2111_43121
    · exact marked2111_2111_41321

/-- Set equality for content (2,1,1,1) and diagram (2,2,1). -/
theorem smallSuffix221_2111 : oddWords tinyShape2111 tinyShape221 = suffixWords tinyShape2111 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent2111 entries2111_full [![3,0,2,1,0]] [({1,2},6),({0,1},8),({0,1,2},9)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact marked221_2111_41321

end LeanSF.QtKostka
