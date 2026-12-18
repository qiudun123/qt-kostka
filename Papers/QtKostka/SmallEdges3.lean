module

public import Papers.QtKostka.SmallShapes3
import Mathlib.Tactic.FinCases

/-!
# Downward edges for size 3

Keep every diagram with one or two columns, including those without vertical edges.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The lower edges and the cutoff at every position of (1,1,1). -/
theorem tinyEdges111 : EdgeTable tinyShape111 {0,1} ![1,2,2] ![1,2,3] := by
  have hd : descentDomain tinyShape111 = {0,1} := by
    ext i
    rw [descentDomain_iff,tinyWidth111]
    fin_cases i <;> decide
  have hl : lower tinyShape111 = ![1,2,2] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape111
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 3, rowAt tinyShape111 i = rowAt tinyShape111 j + 1 →
          colAt tinyShape111 i = colAt tinyShape111 j → j = (![1,2,2] : Fin 3 → Fin 3) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells111 _).1,(tinyCells111 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

/-- The lower edges and the cutoff at every position of (2,1). -/
theorem tinyEdges21 : EdgeTable tinyShape21 {0} ![1,1,2] ![1,3,3] := by
  have hd : descentDomain tinyShape21 = {0} := by
    ext i
    rw [descentDomain_iff,tinyWidth21]
    fin_cases i <;> decide
  have hl : lower tinyShape21 = ![1,1,2] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape21
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 3, rowAt tinyShape21 i = rowAt tinyShape21 j + 1 →
          colAt tinyShape21 i = colAt tinyShape21 j → j = (![1,1,2] : Fin 3 → Fin 3) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells21 _).1,(tinyCells21 _).2]
      fin_cases i <;> decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      rw [hd] at h
      fin_cases i <;> first | rfl | exact (h (by decide)).elim
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i <;> decide

end LeanSF.QtKostka
