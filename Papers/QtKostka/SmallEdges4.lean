module

public import Papers.QtKostka.SmallShapes4
import Mathlib.Tactic.FinCases

/-!
# Downward edges for size 4

Keep every diagram with one or two columns, including those without vertical edges.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The lower edges and the cutoff at every position of (1,1,1,1). -/
theorem tinyEdges1111 : EdgeTable tinyShape1111 {0,1,2} ![1,2,3,3] ![1,2,3,4] := by
  have hd : descentDomain tinyShape1111 = {0,1,2} := by
    ext i
    rw [descentDomain_iff,tinyWidth1111]
    fin_cases i <;> decide
  have hl : lower tinyShape1111 = ![1,2,3,3] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape1111
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 4, rowAt tinyShape1111 i = rowAt tinyShape1111 j + 1 →
          colAt tinyShape1111 i = colAt tinyShape1111 j → j = (![1,2,3,3] : Fin 4 → Fin 4) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells1111 _).1,(tinyCells1111 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The actual field exponents in the reading order of (1,1,1,1). -/
theorem tinyLabels1111 (i : Fin 4) :
    boxLabel (reading tinyShape1111 i) = ![1,2,3,4] i := by
  rw [boxLabel_at_position,tinyWidth1111]
  simp only [(tinyCells1111 _).1,(tinyCells1111 _).2]
  fin_cases i <;> decide

/-- The lower edges and the cutoff at every position of (2,1,1). -/
theorem tinyEdges211 : EdgeTable tinyShape211 {0,1} ![1,2,2,3] ![1,2,4,4] := by
  have hd : descentDomain tinyShape211 = {0,1} := by
    ext i
    rw [descentDomain_iff,tinyWidth211]
    fin_cases i <;> decide
  have hl : lower tinyShape211 = ![1,2,2,3] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape211
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 4, rowAt tinyShape211 i = rowAt tinyShape211 j + 1 →
          colAt tinyShape211 i = colAt tinyShape211 j → j = (![1,2,2,3] : Fin 4 → Fin 4) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells211 _).1,(tinyCells211 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The actual field exponents in the reading order of (2,1,1). -/
theorem tinyLabels211 (i : Fin 4) :
    boxLabel (reading tinyShape211 i) = ![3,4,5,1] i := by
  rw [boxLabel_at_position,tinyWidth211]
  simp only [(tinyCells211 _).1,(tinyCells211 _).2]
  fin_cases i <;> decide

/-- The lower edges and the cutoff at every position of (2,2). -/
theorem tinyEdges22 : EdgeTable squareShape {0,1} ![2,3,2,3] ![2,3,4,4] := by
  have hd : descentDomain squareShape = {0,1} := by
    ext i
    rw [descentDomain_iff,tinyWidth22]
    fin_cases i <;> decide
  have hl : lower squareShape = ![2,3,2,3] := by
    funext i
    by_cases h : i ∈ descentDomain squareShape
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 4, rowAt squareShape i = rowAt squareShape j + 1 →
          colAt squareShape i = colAt squareShape j → j = (![2,3,2,3] : Fin 4 → Fin 4) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells22 _).1,(tinyCells22 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

end LeanSF.QtKostka
