module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor32
public import Papers.QtKostka.MarkWord11111C32W22111
public import Papers.QtKostka.MarkWord11111C32W12211
public import Papers.QtKostka.MarkWord2111C32W22111
public import Papers.QtKostka.MarkWord2111C32W12211
public import Papers.QtKostka.MarkWord221C32W22111
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (3,2)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (3,2) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_32 : oddWords shape32 tinyShape11111 = suffixWords shape32 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent32 entries32_full [![1,1,0,0,0],![0,1,1,0,0]] [({1,3},4),({0,3},5),({0,2},6)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact marked11111_32_22111
    · exact marked11111_32_12211

/-- Set equality for content (3,2) and diagram (2,1,1,1). -/
theorem smallSuffix2111_32 : oddWords shape32 tinyShape2111 = suffixWords shape32 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent32 entries32_full [![1,1,0,0,0],![0,1,1,0,0]] [({1},4),({0},5),({0,2},6)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact marked2111_32_22111
    · exact marked2111_32_12211

/-- Set equality for content (3,2) and diagram (2,2,1). -/
theorem smallSuffix221_32 : oddWords shape32 tinyShape221 = suffixWords shape32 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent32 entries32_full [![1,1,0,0,0]] [(∅,2),({1,2},4),({0},5),({0,2},6)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    subst y
    exact marked221_32_22111

end LeanSF.QtKostka
