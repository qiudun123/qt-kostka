module

public import Papers.QtKostka.FiveInputs
import Mathlib.Tactic.FinCases

/-!
# The actual deletion in Example 1.7

The unique semistandard word has upper row 23 and lower row 111.
Its multiplicity determines exactly one deletion.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Among the twenty words only 23111 is semistandard in shape (3,2). -/
theorem semistandard_five (i : Fin 20) :
    SemistandardWord shape32 (enum311 i).val ↔ i = 3 := by
  simp only [SemistandardWord, TableauColumns, (cells32 _).1, (cells32 _).2,
    Fin.le_def, Fin.lt_def, enum311_val]
  fin_cases i <;> decide

/-- The unique word, independently of its presentation as an index. -/
theorem semistandard_five_iff (w : OutputWord shape311) :
    SemistandardWord shape32 w.val ↔ w = enum311 3 := by
  obtain ⟨i,rfl⟩ := enum311.surjective w
  rw [semistandard_five, enum311.injective.eq_iff]

/-- The multiplicity of the list that is removed. -/
theorem kostka_five : kostkaCount shape32 (partitionRow shape311) = 1 := by
  rw [kostkaCount]
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨enum311 3,(semistandard_five _).mpr rfl⟩,
      fun w => Subtype.ext ((semistandard_five_iff _).mp w.property)⟩

/-- One copy of the first singleton is requested. -/
theorem deletion_five : deletionDemand shape32 5 shape311 = {{0}} := by
  obtain ⟨_,b,c⟩ := example_shape_order
  have h₁ : shape5 ≠ shape41 := ne_of_apply_ne shapeKey c.ne'
  have h₂ : shape5 ≠ shape32 := ne_of_apply_ne shapeKey (b.trans c).ne'
  have h₃ : shape41 ≠ shape32 := ne_of_apply_ne shapeKey b.ne'
  rw [deletionDemand,earlier311]
  simp [h₁,h₂,h₃,inventory_five_empty.1,inventory_five_empty.2,kostka_five,inventory_five_pair]

/-- Example 1.7. Exactly the two stated singletons remain, each with multiplicity one. -/
theorem inventory_five_hook :
    descentInventory shape32 5 shape311 = { {0}, {1} } := by
  rw [descentInventory_sub, input_five_hook, deletion_five]
  decide

/-- The lexicographic binary order puts 01 before 10. -/
theorem binary_five : descentKey ({1} : Finset (Fin 5)) < descentKey {0} := by
  rw [descentKey_lt_iff]
  exact ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,by decide,by decide⟩

/-- The second list for Example 1.9, in increasing order. -/
theorem ordered_five :
    orderedDescents shape32 5 shape311 = [{1},{0}] := by
  refine List.Perm.eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => descentKey_injective 5 (le_antisymm h₁ h₂))
    (orderedDescents_sorted _ _ _) ?_ ?_
  · simp [binary_five.le]
  · rw [← Multiset.coe_eq_coe, orderedDescents_val, inventory_five_hook]
    decide

end LeanSF.QtKostka
