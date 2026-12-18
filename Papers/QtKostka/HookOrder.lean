module

public import Papers.QtKostka.HookStatistics
import Mathlib.Tactic.FinCases

/-!
# The order of the example rows

A non-output line with associated set {1} lies strictly between
the first two output lines, regardless of any of the colors.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The four subsets of the descent domain in the given decreasing order. -/
theorem squareSetOrder :
    (descentDomain squareShape).powerset = {({0,1} : Finset (Fin 4)),{0},{1},∅} ∧
    descentKey ({0} : Finset (Fin 4)) < descentKey {0,1} ∧
    descentKey ({1} : Finset (Fin 4)) < descentKey {0} ∧
    descentKey (∅ : Finset (Fin 4)) < descentKey {1} := by
  rw [squareShape_domain]
  simp only [descentKey_lt_iff]
  decide

/-- Increasing the word index puts the entire output line strictly later. -/
theorem hookOutput_before {i j : Fin 4} (hij : i < j) (a b : Color 4) :
    RowBefore (lam := shape31) squareShape (.inl (hookOutput i),a) (.inl (hookOutput j),b) := by
  have hs : descentKey (descents squareShape (hookOutput j).val) ≤
      descentKey (descents squareShape (hookOutput i).val) := by
    apply le_of_not_gt
    intro hlt
    have he := descentKey_lt_iff.mp hlt
    rw [hookOutput_descents, hookOutput_descents] at he
    revert hij he
    fin_cases i <;> fin_cases j <;> decide
  simp only [RowBefore, tableRowKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, lineSet, lineKey]
  exact hs.lt_or_eq.imp_right fun he => ⟨he.symm,.inl (.inr ⟨trivial,by
    rw [hookOutput_positions, hookOutput_positions]
    exact hookPositions_lt hij⟩)⟩

/-- Exact order of all O rows, including ties of the word broken by color. -/
theorem hookOutput_order (i j : Fin 4) (a b : Color 4) :
    RowBefore (lam := shape31) squareShape (.inl (hookOutput i),a) (.inl (hookOutput j),b) ↔
      i < j ∨ i = j ∧ a < b := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact iff_of_true (hookOutput_before h a b) (.inl h)
  · simp [RowBefore, tableRowKey, Prod.Lex.toLex_lt_toLex]
  · have hh := hookOutput_before h b a
    unfold RowBefore at hh ⊢
    exact iff_of_false hh.not_gt (not_or.mpr ⟨h.not_gt,fun e => h.ne' e.1⟩)

/-- No output line appears before the first row. -/
theorem no_earlier_hookOutput (w : OutputWord shape31) (c : Color 4) :
    ¬ RowBefore (lam := shape31) squareShape (.inl w,c) (.inl (hookOutput 0),zeroColor 4) := by
  obtain ⟨i,rfl⟩ := hookOutput_surjective w
  rw [hookOutput_order]
  exact not_or.mpr ⟨Fin.not_lt_zero _, fun h => Nat.not_lt_zero _ h.2⟩

/-- The position of both flag types with the specified associated set. -/
theorem hookFlag_between (v : StandardWord 4 ⊕ UpperWord shape31)
    (h : lineSet (lam := shape31) squareShape (.inr v) = {0}) (a b c : Color 4) :
    RowBefore (lam := shape31) squareShape (.inl (hookOutput 0),a) (.inr v,b) ∧
    RowBefore (lam := shape31) squareShape (.inr v,b) (.inl (hookOutput 1),c) := by
  have h0 : lineSet (lam := shape31) squareShape (.inl (hookOutput 0)) = {0} :=
    hookOutput_descents 0
  have h1 : lineSet (lam := shape31) squareShape (.inl (hookOutput 1)) = {1} :=
    hookOutput_descents 1
  simp only [RowBefore, tableRowKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj, h0, h1, h]
  refine ⟨.inr ⟨trivial,.inl ?_⟩,.inl squareSetOrder.2.2.1⟩
  cases v
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_succ _))
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_succ _))

end LeanSF.QtKostka
