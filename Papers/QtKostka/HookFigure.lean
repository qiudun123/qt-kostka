module

public import Papers.QtKostka.HookTableaux
import Mathlib.Tactic.FinCases

/-!
# All odd words and both statistics in Figure 5

Each degree from zero through three determines a single output word.
The tableau comparison excludes degree zero. The direct witness at
degree three has already been checked independently.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Degrees in output order. -/
theorem hookOutput_degree (i : Fin 4) :
    fillingDegree squareShape (hookOutput i).val = 3 - i.val := by
  have h := congrArg (fun v => v.2.2.1) (hookOutput_statistics i)
  fin_cases i <;> exact h

/-- No two different output words have the same degree. -/
theorem hookOutput_degree_injective :
    Function.Injective (fun w : OutputWord shape31 => fillingDegree squareShape w.val) := by
  intro w v h
  obtain ⟨i,rfl⟩ := hookOutput_surjective w
  obtain ⟨j,rfl⟩ := hookOutput_surjective v
  change fillingDegree squareShape (hookOutput i).val =
    fillingDegree squareShape (hookOutput j).val at h
  rw [hookOutput_degree, hookOutput_degree] at h
  exact congrArg hookOutput (Fin.ext (by omega))

/-- Exactly the first three words are odd. -/
theorem hookOutput_odd (i : Fin 4) :
    OddFilling squareShape (hookOutput i) ↔ i.val < 3 := by
  rw [oddFilling_of_unique_degree _ (fun _ h => hookOutput_degree_injective h), hookOutput_degree]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨j,rfl⟩ := hookTableau_surjective x
    rw [hookTableau_cocharge] at hx
    omega
  · exact fun h => ⟨hookTableau ⟨i.val,h⟩,hookTableau_cocharge _⟩

/-- The degree fibers of both sets have cardinality one in the three stated degrees. -/
theorem hook_levels (d : ℕ) (h : 1 ≤ d ∧ d ≤ 3) :
    (cochargeLevel shape31 d).card = 1 ∧ (oddLevel shape31 squareShape d).card = 1 := by
  rw [cochargeLevel_card shape31 squareShape, and_self]
  let i : Fin 4 := ⟨3-d,by omega⟩
  have hi : i.val < 3 := by dsimp [i]; omega
  have he : fillingDegree squareShape (hookOutput i).val = d := by
    rw [hookOutput_degree]
    dsimp [i]
    omega
  apply Finset.card_eq_one.mpr
  refine ⟨hookOutput i,?_⟩
  ext w
  simp only [oddLevel, oddWords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hw => hookOutput_degree_injective (hw.2.trans he.symm),by
    rintro rfl
    exact ⟨(hookOutput_odd i).mpr hi,he⟩⟩

/-- The three pairs in Figure 5, in their displayed order. -/
theorem hook_figure (i : Fin 3) :
    let w := hookOutput (i.castLE (by decide))
    OddFilling squareShape w ∧
    (inversion squareShape w.val, majorIndex squareShape w.val) = ![(0,1),(1,1),(1,0)] i := by
  refine ⟨(hookOutput_odd _).mpr i.isLt, ?_⟩
  have h := congrArg (fun v => v.2.2.2) (hookOutput_statistics (i.castLE (by decide)))
  fin_cases i <;> exact h

end LeanSF.QtKostka
