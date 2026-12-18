module

public import Papers.QtKostka.WordFiltration

/-!
# Length estimates for products

Both a product of simple generators and the sorting operator of
Definition 5.3 have filtration degree at most their number of factors.
These estimates hold for arbitrary lists of indices.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {v : V} {d : ℕ}

/-- Concatenation corresponds to multiplication with the first sublist on the left. -/
theorem oppositeProduct_append (U : Fin (n-1) → Module.End K V)
    (r s : List (Fin (n-1))) :
    oppositeProduct U (r ++ s) = oppositeProduct U r * oppositeProduct U s := by
  induction r with
  | nil => rw [List.nil_append, oppositeProduct, one_mul]
  | cons i r ih => rw [List.cons_append, oppositeProduct, ih, oppositeProduct, mul_assoc]

/-- The first index in a recorded list acts first in the reversed product. -/
theorem oppositeProduct_reverse_cons (U : Fin (n-1) → Module.End K V)
    (i : Fin (n-1)) (r : List (Fin (n-1))) (v : V) :
    oppositeProduct U (i::r).reverse v = oppositeProduct U r.reverse (U i v) := by
  rw [List.reverse_cons, oppositeProduct_append, oppositeProduct, oppositeProduct, mul_one,
    Module.End.mul_apply]

/-- Each additional generator increases the length cutoff by at most one. -/
theorem IsWordAction.product_filter (h : IsWordAction B t U)
    (r : List (Fin (n-1))) (hv : v ∈ wordFilter B d) :
    oppositeProduct U r.reverse v ∈ wordFilter B (d + r.length) := by
  induction r generalizing v d with
  | nil => exact hv
  | cons i r ih =>
    rw [oppositeProduct_reverse_cons, List.length_cons,
      show d + (r.length + 1) = (d+1) + r.length by omega]
    exact ih (h.generator_filter i hv)

/-- For arbitrary indices, the product on the initial word only involves lengths at most k. -/
theorem IsWordAction.initial_filter (h : IsWordAction B t U) (hα : IsWeakComposition n α)
    (r : List (Fin (n-1))) :
    oppositeProduct U r.reverse (B (sortedContent hα)) ∈ wordFilter B (r.length + 1) := by
  rw [Nat.add_comm]
  exact h.product_filter _ (wordFilter_sorted hα B)

/-- The same estimate holds for factors of the form (t-1) minus a generator. -/
theorem IsWordAction.sorting_filter (h : IsWordAction B t U)
    (r : List (Fin (n-1))) (hv : v ∈ wordFilter B d) :
    sortingOperator t U r v ∈ wordFilter B (d + r.length) := by
  induction r generalizing v d with
  | nil => exact hv
  | cons i r ih =>
    rw [sortingOperator_cons, List.length_cons,
      show d + (r.length + 1) = (d+1) + r.length by omega]
    exact ih (Submodule.sub_mem _ (Submodule.smul_mem _ _
      (wordFilter_mono B (Nat.le_succ d) hv)) (h.generator_filter i hv))

end LeanSF.QtKostka
