module

public import Papers.QtKostka.HigherRowIdeal

/-!
# The relations of the row cell quotient

On the left ideal of the row element the kernel of the matching
tableau action is exactly the intersection with the higher ideal.
Both containments are proved before assembling the quotient.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- A multiple of the row sum has no unsupported block component. -/
theorem row_component_zero (lam μ : Nat.Partition n) (p : Hecke n (tau n))
    (h : ¬partitionDominanceLE lam μ) :
    shapeProjection μ * (p * rowSymmetrizer n (partitionRow lam) (tau n)) = 0 := by
  apply (shapeProjection_mul_zero μ _).mpr
  have he : tableauAction μ (rowSymmetrizer n (partitionRow lam) (tau n)) = 0 :=
    of_not_not (fun he => h (rowSymmetrizer_dominance he))
  rw [map_mul, he, mul_zero]

/-- Supported components other than the given one lie in the higher ideal. -/
theorem row_component_higher (lam μ : Nat.Partition n) (p : Hecke n (tau n)) (hne : μ ≠ lam) :
    shapeProjection μ * (p * rowSymmetrizer n (partitionRow lam) (tau n)) ∈
      higherRowIdeal lam := by
  by_cases h : partitionDominanceLE lam μ
  · exact higherRowIdeal_right (higherRowIdeal_projection ⟨h,hne⟩) _
  rw [row_component_zero lam μ p h]
  exact Submodule.zero_mem _

/-- In the row ideal the higher terms are exactly the kernel of its own tableau block. -/
theorem row_cell_kernel (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    p * rowSymmetrizer n (partitionRow lam) (tau n) ∈ higherRowIdeal lam ↔
      tableauAction lam (p * rowSymmetrizer n (partitionRow lam) (tau n)) = 0 := by
  refine ⟨higherRowIdeal_annihilates,fun h => ?_⟩
  have he := (shapeProjection_mul_zero lam _).mpr h
  let x := p * rowSymmetrizer n (partitionRow lam) (tau n)
  have hx : ∑ μ : Nat.Partition n, shapeProjection μ * x = x := by
    rw [← Finset.sum_mul, shapeProjection_sum, one_mul]
  change x ∈ _
  rw [← hx]
  apply Submodule.sum_mem
  intro μ _
  by_cases hh : μ = lam
  · subst μ
    rw [show shapeProjection lam * x = 0 from he]
    exact Submodule.zero_mem _
  exact row_component_higher lam μ p hh

end LeanSF.QtKostka
