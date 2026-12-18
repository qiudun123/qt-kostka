module

public import Papers.QtKostka.MultiplicityEntries

/-!
# Decomposing vectors in an arbitrary representation

Collect the entries with their multiplicity spaces left intact.
Only the finite set of matrix units is used at this stage, so no
finite-dimensionality assumption on the entire module is needed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- The product of the row spaces with the appropriate multiplicity coefficients. -/
abbrev MultiplicityVectors (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :=
  ∀ lam : Nat.Partition n, SYT lam → multiplicitySpace ρ lam

/-- Reassembly of the column of entries. -/
noncomputable def multiplicityAssemble (w : MultiplicityVectors ρ) : V :=
  ∑ μ : Nat.Partition n, ∑ y : SYT μ, multiplicityPut ρ y (w μ y)

/-- The reassembled vector has exactly the inputs as entries. -/
theorem multiplicityEntry_assemble (w : MultiplicityVectors ρ) (x : SYT lam) :
    multiplicityEntry ρ x (multiplicityAssemble w) = w lam x := by
  rw [multiplicityAssemble, map_sum, Finset.sum_eq_single_of_mem lam (Finset.mem_univ _)]
  · rw [map_sum, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact multiplicityEntry_put _ _
    · exact fun _ _ h => multiplicityEntry_other h.symm _
  · intro μ _ h
    rw [map_sum]
    exact Finset.sum_eq_zero fun y _ => multiplicityEntry_off _ _ h.symm _

/-- Decomposition by rows with coefficients in the images of the diagonal units. -/
noncomputable def multiplicityCoordinates
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    V ≃ₗ[ColorField n] MultiplicityVectors ρ where
  toFun v _ x := multiplicityEntry ρ x v
  invFun := multiplicityAssemble
  left_inv v := by
    simp only [multiplicityAssemble, multiplicityPut_entry, tableauUnit_sum]
  right_inv w := funext fun _ => funext fun x => multiplicityEntry_assemble w x
  map_add' v w := funext fun _ => funext fun x => map_add (multiplicityEntry ρ x) v w
  map_smul' c v := funext fun _ => funext fun x => map_smul (multiplicityEntry ρ x) c v

/-- Coordinate evaluation is projection by the corresponding row unit. -/
theorem multiplicityCoordinates_apply (x : SYT lam) (v : V) :
    multiplicityCoordinates ρ v lam x = multiplicityEntry ρ x v := rfl

end LeanSF.QtKostka
