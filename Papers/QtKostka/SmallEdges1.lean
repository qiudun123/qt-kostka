module

public import Papers.QtKostka.SmallShapes1
import Mathlib.Tactic.FinCases

/-!
# Downward edges for size 1

Keep every diagram with one or two columns, including those without vertical edges.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Matrix

/-- The lower edges and the cutoff at every position of (1). -/
theorem tinyEdges1 : EdgeTable tinyShape1 ∅ ![0] ![1] := by
  have hd : descentDomain tinyShape1 = ∅ := by
    ext i
    rw [descentDomain_iff,tinyWidth1]
    fin_cases i; decide
  have hl : lower tinyShape1 = ![0] := by
    funext i
    by_cases h : i ∈ descentDomain tinyShape1
    · obtain ⟨hr,hc⟩ := lower_spec h
      suffices ∀ j : Fin 1, rowAt tinyShape1 i = rowAt tinyShape1 j + 1 →
          colAt tinyShape1 i = colAt tinyShape1 j → j = (![0] : Fin 1 → Fin 1) i from
        this _ hr.symm hc.symm
      simp only [(tinyCells1 _).1,(tinyCells1 _).2]
      fin_cases i; decide
    · rw [lower,dite_eq_right (mt mem_descentDomain.mpr h)]
      fin_cases i; rfl
  refine ⟨hd,hl,?_⟩
  funext i
  rw [cutoff,hd,hl]
  fin_cases i; decide

end LeanSF.QtKostka
