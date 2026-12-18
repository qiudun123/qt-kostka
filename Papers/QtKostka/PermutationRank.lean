module

public import Papers.QtKostka.ColumnImage

/-!
# The rank of the sorting map on the inducing permutation module

The column class spans the target and lies in the range. This is the
permutation module calculation in the first part of Theorem 5.4.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- The entire quotient is spanned by the specified column class. -/
theorem columnClass_span (lam : Nat.Partition n) :
    Submodule.span (ColorField n) {columnClass lam} = ⊤ := by
  obtain ⟨b,hb⟩ := increasingBlocks n _ _ _ _ (rows_total lam) (rows_total lam.conjugate)
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  rw [eq_columnStrict x, hb]
  exact Submodule.subset_span (Set.mem_singleton _)

/-- The map on the inducing permutation module is surjective. -/
theorem range_partitionSortingMap_permutation (lam : Nat.Partition n) :
    LinearMap.range (partitionSortingMap lam (tau n)
      (permutationOperators n (partitionRow lam))) = ⊤ := by
  apply top_unique
  rw [← columnClass_span lam]
  apply Submodule.span_le.mpr
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact ⟨initialInvariant lam, partitionSortingMap_initial lam⟩

/-- The rank calculation for M^λ in Theorem 5.4. -/
theorem rank_partitionSortingMap_permutation (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (permutationOperators n (partitionRow lam)))) = 1 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [range_partitionSortingMap_permutation, finrank_top]
  exact finrank_column_sign lam

end LeanSF.QtKostka
