module

public import Papers.QtKostka.RowSupport

/-!
# Extracting matrix units from the row sum

A nonzero entry on the matching tableau block produces every matrix
unit of that block by multiplication on the left and on the right.
In particular its whole central projection lies in the generated ideal.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- A nonzero entry of the row sum on its own shape. -/
theorem rowSymmetrizer_entry (lam : Nat.Partition n) :
    ∃ x y : SYT lam, tableauEntry (rowSymmetrizer n (partitionRow lam) (tau n)) x y ≠ 0 := by
  by_contra! h
  apply rowSymmetrizer_self lam
  apply LinearMap.ext
  intro v
  funext x
  rw [← tableauEntry_sum]
  simp only [h, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply, Pi.zero_apply]

/-- A matrix unit on each side isolates one entry, with every other block zero. -/
theorem tableauUnit_sandwich (p : Hecke n (tau n)) (x y i j : SYT lam) :
    tableauUnit i x * p * tableauUnit y j = tableauEntry p x y • tableauUnit i j := by
  rw [tableauUnit_row, Finset.sum_mul, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [smul_mul_assoc, tableauUnit_mul]
  · intro z _ hz
    rw [smul_mul_assoc, tableauUnit_mismatch _ _ _ _ hz, smul_zero]

/-- Each matrix unit of the matching shape belongs to the two-sided ideal of the row sum. -/
theorem rowSymmetrizer_unit (i j : SYT lam) :
    ∃ a b : Hecke n (tau n), a * rowSymmetrizer n (partitionRow lam) (tau n) * b =
      tableauUnit i j := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  obtain ⟨x,y,he⟩ := rowSymmetrizer_entry lam
  let p := rowSymmetrizer n (partitionRow lam) (tau n)
  refine ⟨(tableauEntry p x y)⁻¹ • tableauUnit i x,tableauUnit y j,?_⟩
  rw [smul_mul_assoc, smul_mul_assoc, tableauUnit_sandwich]
  exact inv_smul_smul₀ he _

/-- A nonzero vector obtained from the matching row sum. -/
theorem rowSymmetrizer_vector (lam : Nat.Partition n) :
    ∃ v : TableauSpace lam,
      tableauAction lam (rowSymmetrizer n (partitionRow lam) (tau n)) v ≠ 0 := by
  obtain ⟨x,y,h⟩ := rowSymmetrizer_entry lam
  exact ⟨tableauDelta y,fun he => h (congrFun he x)⟩

end LeanSF.QtKostka
