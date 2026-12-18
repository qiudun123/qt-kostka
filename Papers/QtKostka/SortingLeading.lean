module

public import Papers.QtKostka.FilteredProduct

/-!
# The leading product of the sorting element

After subtracting the product of all the generators, every remaining
term has strictly smaller filtration degree. The sign of the top term
is one in characteristic two.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {v : V} {d : ℕ} [CharP K 2]

/-- All terms other than the full product lose at least one step of the filtration. -/
theorem IsWordAction.sorting_leading (h : IsWordAction B t U)
    (r : List (Fin (n-1))) (hv : v ∈ wordFilter B (d+1)) :
    sortingOperator t U r v - oppositeProduct U r.reverse v ∈ wordFilter B (d + r.length) := by
  induction r generalizing v d with
  | nil =>
    change v - v ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons i r ih =>
    rw [sortingOperator_cons, sub_eq_add_neg ((t-1) • v), binary_vector_neg K, map_add,
      map_smul, oppositeProduct_reverse_cons, add_sub_assoc, List.length_cons,
      show d + (r.length + 1) = (d+1) + r.length by omega]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h.sorting_filter r hv))
      (ih (h.generator_filter i hv))

variable {lam : Nat.Partition n}
  {A : Module.Basis (ContentWords n (partitionRow lam)) K V}

/-- The entire part of the filtration below the column length dies in the sign quotient. -/
theorem IsWordAction.short_le_ker (h : IsWordAction A t U) (ht : 1 < n → 1+t ≠ 0) :
    wordFilter A (sortingSteps lam).length ≤
      LinearMap.ker (signRelations (partitionRow lam.conjugate) U).mkQ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  apply LinearMap.mem_ker.mpr
  by_contra hz
  have he := h.minimum_length ht (w := x) hz
  rw [← (sortingSteps_length lam).2.1, rowPermutation_inversions] at he
  exact hx.not_ge he

/-- Every product of fewer than u generators on the initial word has zero class. -/
theorem IsWordAction.short_product (h : IsWordAction A t U) (ht : 1 < n → 1+t ≠ 0)
    {r : List (Fin (n-1))} (hr : r.length < (sortingSteps lam).length) :
    (signRelations (partitionRow lam.conjugate) U).mkQ
      (oppositeProduct U r.reverse (A (sortedContent (rows_total lam)))) = 0 :=
  LinearMap.mem_ker.mp (h.short_le_ker ht
    (wordFilter_mono A hr (h.initial_filter (rows_total lam) r)))

/-- In the sign quotient the sorting element has just the full product on the initial vector. -/
theorem IsWordAction.sorting_class (h : IsWordAction A t U) (ht : 1 < n → 1+t ≠ 0) :
    (signRelations (partitionRow lam.conjugate) U).mkQ
      (sortingOperator t U (sortingSteps lam) (A (sortedContent (rows_total lam)))) =
    (signRelations (partitionRow lam.conjugate) U).mkQ
      (oppositeProduct U (sortingSteps lam).reverse (A (sortedContent (rows_total lam)))) := by
  have hl := h.sorting_leading (d := 0) (sortingSteps lam) (wordFilter_sorted (rows_total lam) A)
  rw [Nat.zero_add] at hl
  exact sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp (h.short_le_ker ht hl))

end LeanSF.QtKostka
