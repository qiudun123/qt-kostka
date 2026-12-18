module

public import Papers.QtKostka.ExchangeValues

/-!
# Iterating the exchange on the multiset of pairs

The list of positions is traversed from the last index back to the
first. The value of the resulting list is the actual opposite product
acting on the sum of the original colored monomials.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam : Nat.Partition n}

/-- Apply one generator simultaneously to all current terms. -/
theorem exchangeList_value (μ : Nat.Partition n) (i : Fin (n-1)) (ps : List (ColoredTerm n)) :
    termValue μ (ps.flatMap (exchangeOutputs i)) = fillingOperator μ true i (termValue μ ps) := by
  induction ps with
  | nil => simp [termValue]
  | cons p ps ih =>
    rw [List.flatMap_cons, termValue_append, exchangeOutputs_value, ih, termValue_cons, map_add]

/-- Evaluate the whole list of recorded exchanges in the opposite order. -/
theorem exchangePass_value (μ : Nat.Partition n) (r : List (Fin (n-1))) (ps : List (ColoredTerm n)) :
    termValue μ (exchangePass r ps) =
      oppositeProduct (fillingOperator μ true) r (termValue μ ps) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [exchangePass, oppositeProduct, Module.End.mul_apply, exchangeList_value, ih]

/-- The U column product acts on the actual initial block polynomial. -/
theorem upperTerms_value (μ : Nat.Partition n) (e : Admissible n (partitionRow lam.conjugate))
    (z : Color n) :
    termValue μ (upperTerms lam e z) =
      oppositeProduct (fillingOperator μ true) (sortingSteps lam) (colorPower z • blockValue μ e) := by
  rw [upperTerms, exchangePass_value, initialTerms_value]

/-- The value before the discard step, expressed separately for both column types. -/
theorem columnTerms_value (μ : Nat.Partition n) (C : TableColumn lam) :
    termValue μ (columnTerms C) =
      colorPower C.2 • lowerVector μ C.1 +
        oppositeProduct (fillingOperator μ true) (sortingSteps lam)
          (colorPower C.2 • upperVector μ C.1) := by
  obtain ⟨e | e,z⟩ := C
  · rw [columnTerms_left, lowerVector, upperVector, smul_zero, map_zero, add_zero]
  · rw [columnTerms, upperTerms_value, lowerVector, upperVector, smul_zero, zero_add]

/-- The sum over all the columns before testing the blocks of λ. -/
theorem sum_columnTerms (μ : Nat.Partition n) (S : Finset (TableColumn lam)) :
    (∑ C ∈ S, termValue μ (columnTerms C)) =
      lowerValues μ S + oppositeProduct (fillingOperator μ true) (sortingSteps lam)
        (upperValues μ S) := by
  simp only [columnTerms_value, Finset.sum_add_distrib, lowerValues_sum, upperValues_sum, map_sum]

end LeanSF.QtKostka
