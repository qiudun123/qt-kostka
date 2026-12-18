module

public import Papers.QtKostka.SmallEdges5
public import Papers.QtKostka.TableFor221
public import Papers.QtKostka.MarkWord11111C221W32211
public import Papers.QtKostka.MarkWord11111C221W23211
public import Papers.QtKostka.MarkWord11111C221W23121
public import Papers.QtKostka.MarkWord2111C221W32211
public import Papers.QtKostka.MarkWord2111C221W23211
public import Papers.QtKostka.MarkWord2111C221W23121
public import Papers.QtKostka.MarkWord221C221W23211
public import Papers.QtKostka.MarkWord221C221W23121
import Mathlib.Tactic.FinCases

/-!
# Comparing odd and suffix words of content (2,2,1)

For each diagram of width at most two, list the mixed cases and the
statistics of the fibers consisting entirely of suffix words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- Set equality for content (2,2,1) and diagram (1,1,1,1,1). -/
theorem smallSuffix11111_221 : oddWords tinyShape221 tinyShape11111 = suffixWords tinyShape221 := by
  apply suffix_eq_of_table (tinyWidth11111.trans_le (by decide)) tinyEdges11111
    tinyContent221 entries221_full [![2,1,1,0,0],![1,2,1,0,0],![1,2,0,1,0]] [({0,2,3},7),({0,1,3},8)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact marked11111_221_32211
    · exact marked11111_221_23211
    · exact marked11111_221_23121

/-- Set equality for content (2,2,1) and diagram (2,1,1,1). -/
theorem smallSuffix2111_221 : oddWords tinyShape221 tinyShape2111 = suffixWords tinyShape221 := by
  apply suffix_eq_of_table (tinyWidth2111.trans_le (by decide)) tinyEdges2111
    tinyContent221 entries221_full [![2,1,1,0,0],![1,2,1,0,0],![1,2,0,1,0]] [({0,2},7),({0,1},8)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact marked2111_221_32211
    · exact marked2111_221_23211
    · exact marked2111_221_23121

/-- Set equality for content (2,2,1) and diagram (2,2,1). -/
theorem smallSuffix221_221 : oddWords tinyShape221 tinyShape221 = suffixWords tinyShape221 := by
  apply suffix_eq_of_table (tinyWidth221.trans_le (by decide)) tinyEdges221
    tinyContent221 entries221_full [![1,2,1,0,0],![1,2,0,1,0]] [({0},6),({0,2},7),({0,1,2},8)]
  · unfold Yamanouchi
    apply everyEntry
    decide
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact marked221_221_23211
    · exact marked221_221_23121

end LeanSF.QtKostka
