module

public import Papers.QtKostka.FourPlacements
import Mathlib.Tactic.FinCases

/-!
# Placements on the five relevant lines of the square

The repeated 1 produces two block bijections on each U line, and
six on the output line. Each listed map is a permutation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The two refinements of each U word in the order used in Section 2.2. -/
def hookUpperMaps (i : Fin 4) : List (Fin 4 → Fin 4) :=
  ![[![0,3,1,2], ![1,3,0,2]],
    [![2,3,0,1], ![2,3,1,0]],
    [![3,0,2,1], ![3,1,2,0]],
    [![3,2,0,1], ![3,2,1,0]]] i

/-- The six refinements of 2111, recording where each of the first three exponents goes. -/
def hookOutputMaps : List (Fin 4 → Fin 4) :=
  [![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

/-- All the indicated U maps and no others. -/
theorem hookUpper_refinements (i : Fin 4) :
    ListsRefinements (hookUpper (i.castLE (by decide))) (hookUpperMaps i) := by
  rw [hookUpper, relabel_lists]
  apply checkRefinements_four
  · fin_cases i <;> decide
  · intro g hg
    fin_cases i <;> simp [hookUpperMaps] at hg <;> rcases hg with rfl | rfl <;> decide
  · have hb : ∀ a : Fin 3, labelBlock 4 content211 a =
        ![({0,1} : Finset (Fin 4)), {2}, {3}] a := by decide
    intro x hx y hy z hz t ht
    fin_cases i <;>
      simp [hb, hookUpperWords] at hx hy hz ht
    all_goals first | subst x | (rcases hx with rfl | rfl)
    all_goals first | subst y | (rcases hy with rfl | rfl)
    all_goals first | subst z | (rcases hz with rfl | rfl)
    all_goals first | subst t | (rcases ht with rfl | rfl)
    all_goals decide

/-- All the indicated O maps and no others. -/
theorem hookOutput_refinements : ListsRefinements (hookOutput 0) hookOutputMaps := by
  rw [hookOutput, relabel_lists]
  apply checkRefinements_four
  · decide
  · intro g hg
    simp [hookOutputMaps] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hb : ∀ a : Fin 2, labelBlock 4 content31 a =
        ![({0,1,2} : Finset (Fin 4)), {3}] a := by decide
    intro x hx y hy z hz t ht
    simp [hb, hookWords] at hx hy hz ht
    subst x
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl <;> decide

/-- The discard test on the first three positions. -/
theorem hookOutput_distinct (e : Fin 4 → ℕ) :
    BlockDistinct (partitionRow shape31) e ↔ e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2 := by
  rw [relabel_distinct content31_rows]
  have h0 : labelBlock 4 content31 0 = {0,1,2} := by decide
  have h1 : labelBlock 4 content31 1 = {3} := by decide
  constructor
  · intro h
    have hu := h 0
    rw [h0] at hu
    exact ⟨fun he => (by decide : (0 : Fin 4) ≠ 1) (hu (by simp) (by simp) he),
      fun he => (by decide : (0 : Fin 4) ≠ 2) (hu (by simp) (by simp) he),
      fun he => (by decide : (1 : Fin 4) ≠ 2) (hu (by simp) (by simp) he)⟩
  · rintro ⟨ha,hb,hc⟩ a i hi j hj he
    have he2 : a = 0 ∨ a = 1 := (by decide : ∀ u : Fin 2, u = 0 ∨ u = 1) a
    rcases he2 with rfl | rfl
    · simp only [h0,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first
        | rfl | exact False.elim (ha he) | exact False.elim (hb he) | exact False.elim (hc he)
        | exact False.elim (ha he.symm) | exact False.elim (hb he.symm) | exact False.elim (hc he.symm)
    · simp only [h1,Finset.mem_coe,Finset.mem_singleton] at hi hj
      exact hi.trans hj.symm

end LeanSF.QtKostka
