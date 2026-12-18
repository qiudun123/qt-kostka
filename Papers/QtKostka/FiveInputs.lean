module

public import Papers.QtKostka.FiveFibers
import Mathlib.Tactic.FinCases

/-!
# Initial multisets in Example 1.7

Compute the exact multiplicities before the removal of any copies.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Neither of the two leading shapes contributes a word. -/
theorem input_five_empty :
    descentInput shape32 5 shape5 = 0 ∧ descentInput shape32 5 shape41 = 0 := by
  rw [enumOutput_input _ _ _ _ degreeFive_5, enumOutput_input _ _ _ _ degreeFive_41]
  simp

/-- The descent multiset from the single word of content (3,2). -/
theorem input_five_pair :
    descentInput shape32 5 shape32 = {{0}} := by
  have h : descents shape32 (enum32 0).val = {0} := congrArg Prod.fst statistics_21121
  rw [enumOutput_input _ _ _ _ degreeFive_32]
  simp [h]

/-- Two copies of the first descent set and one of the second. -/
theorem input_five_hook :
    descentInput shape32 5 shape311 = { {0}, {0}, {1} } := by
  have h₁ : descents shape32 (enum311 0).val = {0} := congrArg Prod.fst statistics_21131
  have h₂ : descents shape32 (enum311 1).val = {0} := congrArg Prod.fst statistics_31121
  have h₃ : descents shape32 (enum311 2).val = {1} := congrArg Prod.fst statistics_13211
  rw [enumOutput_input _ _ _ _ degreeFive_311,
    show ({0,1,2} : Finset (Fin 20)).val = ({0,1,2} : Multiset (Fin 20)) by decide]
  simp [h₁,h₂,h₃]

/-- An empty input cannot yield any entries. -/
theorem inventory_empty_of_input (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n)
    (h : descentInput μ d lam = 0) : descentInventory μ d lam = 0 := by
  rw [descentInventory_sub,h]
  simp

/-- Predecessors of the two-row shape contribute empty lists. -/
theorem inventory_five_empty :
    descentInventory shape32 5 shape5 = 0 ∧ descentInventory shape32 5 shape41 = 0 :=
  ⟨inventory_empty_of_input _ _ _ input_five_empty.1,
   inventory_empty_of_input _ _ _ input_five_empty.2⟩

/-- The only entry of the two-row list survives. -/
theorem inventory_five_pair :
    descentInventory shape32 5 shape32 = {{0}} := by
  have h : shape5 ≠ shape41 := ne_of_apply_ne shapeKey example_shape_order.2.2.ne'
  rw [descentInventory_sub,input_five_pair,deletionDemand,earlier32]
  simp [h,inventory_five_empty.1,inventory_five_empty.2]

end LeanSF.QtKostka
