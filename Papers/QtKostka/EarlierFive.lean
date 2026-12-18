module

public import Papers.QtKostka.ExampleShapeKeys
import Mathlib.Tactic.FinCases

/-!
# Classifying all preceding partitions

No partition is removed from the comparison by an assumed list.
The total and antitonicity of the padded rows force the four shapes.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The only partitions of five with first part at least three. -/
theorem earlier_five_cases (ν : Nat.Partition 5) (h : shapeKey shape311 ≤ shapeKey ν) :
    ν = shape5 ∨ ν = shape41 ∨ ν = shape32 ∨ ν = shape311 := by
  let a := partitionPaddedRow ν
  have h0 : 3 ≤ a 0 := by
    by_contra! hl
    apply h.not_gt
    rw [key311]
    exact ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,hl⟩
  have ht : a 0 + a 1 + a 2 + a 3 + a 4 = 5 := by
    have he := partitionRowPrefix_stable ν (partitionLength_le_degree ν)
    rw [partitionRowPrefix_succ ν 4, partitionRowPrefix_succ ν 3, partitionRowPrefix_succ ν 2,
      partitionRowPrefix_succ ν 1, partitionRowPrefix_succ ν 0, partitionRowPrefix_zero,zero_add] at he
    exact he
  have h12 : a 2 ≤ a 1 := partitionPaddedRow_antitone ν (by decide : 1 ≤ 2)
  have h23 : a 3 ≤ a 2 := partitionPaddedRow_antitone ν (by decide : 2 ≤ 3)
  have h34 : a 4 ≤ a 3 := partitionPaddedRow_antitone ν (by decide : 3 ≤ 4)
  have ha : a 0 = 5 ∨ a 0 = 4 ∨ a 1 = 2 ∨ a 2 = 1 := by omega
  have hk : shapeKey ν = toLex (fun i : Fin 5 => a i.val) := rfl
  rcases ha with ha | ha | ha | ha
  · left
    apply shapeKey_injective 5
    rw [hk,key5]
    apply congrArg toLex
    funext i
    fin_cases i <;> simp <;> omega
  · right; left
    apply shapeKey_injective 5
    rw [hk,key41]
    apply congrArg toLex
    funext i
    fin_cases i <;> simp <;> omega
  · right; right; left
    apply shapeKey_injective 5
    rw [hk,key32]
    apply congrArg toLex
    funext i
    fin_cases i <;> simp <;> omega
  · right; right; right
    apply shapeKey_injective 5
    rw [hk,key311]
    apply congrArg toLex
    funext i
    fin_cases i <;> simp <;> omega

/-- The predecessors of (3,1,1). -/
theorem earlier311 : earlierShapes shape311 = {shape5,shape41,shape32} := by
  obtain ⟨a,b,c⟩ := example_shape_order
  ext ν
  simp only [earlierShapes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    exact (earlier_five_cases ν h.le).imp_right fun e =>
      e.imp_right fun f => f.resolve_right (ne_of_apply_ne shapeKey h.ne')
  · rintro (rfl | rfl | rfl)
    exacts [a.trans (b.trans c),a.trans b,a]

/-- The predecessors of (3,2). -/
theorem earlier32 : earlierShapes shape32 = {shape5,shape41} := by
  obtain ⟨a,b,c⟩ := example_shape_order
  ext ν
  simp only [earlierShapes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    have he : ν ∈ earlierShapes shape311 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.trans h⟩
    rw [earlier311,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at he
    exact he.imp_right fun e => e.resolve_right (ne_of_apply_ne shapeKey h.ne')
  · rintro (rfl | rfl)
    exacts [b.trans c,b]

end LeanSF.QtKostka
