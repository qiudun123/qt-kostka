module

public import Papers.QtKostka.SmallShapes5
import Mathlib.Tactic.FinCases

/-!
# Downward edges for size 5

Keep every diagram with one or two columns, including those without vertical edges.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The lower edges and the cutoff at every position of (1,1,1,1,1). -/
theorem tinyEdges11111 : EdgeTable tinyShape11111 {0,1,2,3} ![1,2,3,4,4] ![1,2,3,4,5] := by
  have hd : descentDomain tinyShape11111 = {0,1,2,3} := by
    ext i
    rw [descentDomain_iff,tinyWidth11111]
    fin_cases i <;> decide
  have hl : lower tinyShape11111 = ![1,2,3,4,4] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape11111
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 5, rowAt tinyShape11111 i = rowAt tinyShape11111 j + 1 →
          colAt tinyShape11111 i = colAt tinyShape11111 j → j = (![1,2,3,4,4] : Fin 5 → Fin 5) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells11111 _).1,(tinyCells11111 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The actual field exponents in the reading order of (1,1,1,1,1). -/
theorem tinyLabels11111 (i : Fin 5) :
    boxLabel (reading tinyShape11111 i) = ![1,2,3,4,5] i := by
  rw [boxLabel_at_position,tinyWidth11111]
  simp only [(tinyCells11111 _).1,(tinyCells11111 _).2]
  fin_cases i <;> decide

/-- The lower edges and the cutoff at every position of (2,1,1,1). -/
theorem tinyEdges2111 : EdgeTable tinyShape2111 {0,1,2} ![1,2,3,3,4] ![1,2,3,5,5] := by
  have hd : descentDomain tinyShape2111 = {0,1,2} := by
    ext i
    rw [descentDomain_iff,tinyWidth2111]
    fin_cases i <;> decide
  have hl : lower tinyShape2111 = ![1,2,3,3,4] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape2111
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 5, rowAt tinyShape2111 i = rowAt tinyShape2111 j + 1 →
          colAt tinyShape2111 i = colAt tinyShape2111 j → j = (![1,2,3,3,4] : Fin 5 → Fin 5) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells2111 _).1,(tinyCells2111 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The actual field exponents in the reading order of (2,1,1,1). -/
theorem tinyLabels2111 (i : Fin 5) :
    boxLabel (reading tinyShape2111 i) = ![3,4,5,6,1] i := by
  rw [boxLabel_at_position,tinyWidth2111]
  simp only [(tinyCells2111 _).1,(tinyCells2111 _).2]
  fin_cases i <;> decide

/-- The lower edges and the cutoff at every position of (2,2,1). -/
theorem tinyEdges221 : EdgeTable tinyShape221 {0,1,2} ![1,3,4,3,4] ![1,3,4,5,5] := by
  have hd : descentDomain tinyShape221 = {0,1,2} := by
    ext i
    rw [descentDomain_iff,tinyWidth221]
    fin_cases i <;> decide
  have hl : lower tinyShape221 = ![1,3,4,3,4] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape221
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 5, rowAt tinyShape221 i = rowAt tinyShape221 j + 1 →
          colAt tinyShape221 i = colAt tinyShape221 j → j = (![1,3,4,3,4] : Fin 5 → Fin 5) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells221 _).1,(tinyCells221 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The actual field exponents in the reading order of (2,2,1). -/
theorem tinyLabels221 (i : Fin 5) :
    boxLabel (reading tinyShape221 i) = ![4,5,1,6,2] i := by
  rw [boxLabel_at_position,tinyWidth221]
  simp only [(tinyCells221 _).1,(tinyCells221 _).2]
  fin_cases i <;> decide

end LeanSF.QtKostka
