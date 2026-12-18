module

public import Papers.QtKostka.SmallShapes2
import Mathlib.Tactic.FinCases

/-!
# Downward edges for size 2

Keep every diagram with one or two columns, including those without vertical edges.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The lower edges and the cutoff at every position of (1,1). -/
theorem tinyEdges11 : EdgeTable tinyShape11 {0} ![1,1] ![1,2] := by
  have hd : descentDomain tinyShape11 = {0} := by
    ext i
    rw [descentDomain_iff,tinyWidth11]
    fin_cases i <;> decide
  have hl : lower tinyShape11 = ![1,1] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape11
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 2, rowAt tinyShape11 i = rowAt tinyShape11 j + 1 →
          colAt tinyShape11 i = colAt tinyShape11 j → j = (![1,1] : Fin 2 → Fin 2) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells11 _).1,(tinyCells11 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The lower edges and the cutoff at every position of (2). -/
theorem tinyEdges2 : EdgeTable tinyShape2 ∅ ![0,1] ![2,2] := by
  have hd : descentDomain tinyShape2 = ∅ := by
    ext i
    rw [descentDomain_iff,tinyWidth2]
    fin_cases i <;> decide
  have hl : lower tinyShape2 = ![0,1] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape2
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 2, rowAt tinyShape2 i = rowAt tinyShape2 j + 1 →
          colAt tinyShape2 i = colAt tinyShape2 j → j = (![0,1] : Fin 2 → Fin 2) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells2 _).1,(tinyCells2 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      fin_cases i <;> rfl
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

end LeanSF.QtKostka
