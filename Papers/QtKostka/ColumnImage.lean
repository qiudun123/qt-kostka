module

public import Papers.QtKostka.SortingLeading

/-!
# Image of the initial vector

Use the exact row expression calculated from the leftmost exchanges.
In the tensor basis its product takes the initial word to the column
word. All lower length terms vanish after applying the quotient.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- The sequence read backwards is a reduced row expression for the column word. -/
theorem columnWord_reduced (lam : Nat.Partition n) :
    RowReduced (columnContent lam).val (sortingSteps lam).reverse :=
  ⟨(sortingSteps_products lam).2, sortingSteps_reverse_reduced lam⟩

/-- The full generator product on one tensor one gives the normalized column vector. -/
theorem column_full_product (lam : Nat.Partition n) :
    oppositeProduct (permutationOperators n (partitionRow lam)) (sortingSteps lam).reverse
      (inducedUnit n (partitionRow lam) (tau n)) =
      inducedBasis (rows_total lam) (tau n) (columnContent lam) := by
  unfold permutationOperators
  rw [← rowProduct_action, inducedAction_unit, inducedBasis_eq_tensor _ _ (columnWord_reduced lam)]

/-- The class of the column vector in the sign quotient. -/
noncomputable def columnClass (lam : Nat.Partition n) :
    SignQuotient (partitionRow lam.conjugate) (permutationOperators n (partitionRow lam)) :=
  (signRelations (partitionRow lam.conjugate) (permutationOperators n (partitionRow lam))).mkQ
    (inducedBasis (rows_total lam) (tau n) (columnContent lam))

/-- It is nonzero since it is the unique basis element from Lemma 5.1. -/
theorem columnClass_ne_zero (lam : Nat.Partition n) : columnClass lam ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  exact (isWordAction_induced (rows_total lam) (tau n)).column_ne_zero one_add_tau_ne_zero

/-- The tensor generator belongs to the domain of the sorting map. -/
noncomputable def initialInvariant (lam : Nat.Partition n) :
    fixedSpace (partitionRow lam) (tau n) (permutationOperators n (partitionRow lam)) :=
  ⟨inducedUnit n (partitionRow lam) (tau n), inducedUnit_invariant _ _ _⟩

/-- The actual sorting map sends the initial vector to the class of b. -/
theorem partitionSortingMap_initial (lam : Nat.Partition n) :
    partitionSortingMap lam (tau n) (permutationOperators n (partitionRow lam))
      (initialInvariant lam) = columnClass lam := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  have h := (isWordAction_induced (rows_total lam) (tau n)).sorting_class one_add_tau_ne_zero
  rw [inducedBasis_sorted] at h
  refine h.trans ?_
  exact congrArg (signRelations (partitionRow lam.conjugate)
    (permutationOperators n (partitionRow lam))).mkQ (column_full_product lam)

end LeanSF.QtKostka
