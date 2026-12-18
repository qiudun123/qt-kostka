module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor311
public import Papers.QtKostka.MarkWord11111C311W31211
public import Papers.QtKostka.MarkWord11111C311W31121
public import Papers.QtKostka.MarkWord11111C311W13121
public import Papers.QtKostka.MarkWord2111C311W31211
public import Papers.QtKostka.MarkWord2111C311W31121
public import Papers.QtKostka.MarkWord2111C311W13121
public import Papers.QtKostka.MarkWord221C311W31211
public import Papers.QtKostka.MarkWord221C311W31121
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (3,1,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (3,1,1) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_311 : oddWords shape311 tinyShape11111 = suffixWords shape311 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent311 entries311_full [![2,0,1,0,0],![2,0,0,1,0],![0,2,0,1,0]] [({2,3},3),({1,2},5),({0,1},7)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact marked11111_311_31211
    · exact marked11111_311_31121
    · exact marked11111_311_13121

/-- Set equality for content (3,1,1) and diagram (2,1,1,1). -/
theorem smallSuffix2111_311 : oddWords shape311 tinyShape2111 = suffixWords shape311 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent311 entries311_full [![2,0,1,0,0],![2,0,0,1,0],![0,2,0,1,0]] [({2},3),({1,2},5),({0,1},7)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact marked2111_311_31211
    · exact marked2111_311_31121
    · exact marked2111_311_13121

/-- Set equality for content (3,1,1) and diagram (2,2,1). -/
theorem smallSuffix221_311 : oddWords shape311 tinyShape221 = suffixWords shape311 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent311 entries311_full [![2,0,1,0,0],![2,0,0,1,0]] [({2},3),({1},4),({1,2},5),({0,1},7)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact marked221_311_31211
    · exact marked221_311_31121

end LeanSF.QtKostka
