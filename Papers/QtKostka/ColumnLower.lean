module

public import Papers.QtKostka.ColumnStrict
public import Papers.QtKostka.SortedTelescope

/-!
# Minimum inversion length for a nonzero class

The sign quotient of the permutation module of shape λ for blocks
of type λ' has a single basis vector. Nonzero classes must sort to
the column word, which has the required minimum length.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
  {lam : Nat.Partition n}

/-- The column word with its certified content. -/
noncomputable def columnContent (lam : Nat.Partition n) :
    ContentWords n (partitionRow lam) := ⟨columnWord lam, columnWord_content lam⟩

/-- The index of the unique surviving class. -/
noncomputable def columnStrict (lam : Nat.Partition n) :
    StrictWords n (partitionRow lam) (partitionRow lam.conjugate) :=
  ⟨columnContent lam, columnWord_strict lam⟩

/-- No other basis index is possible. -/
theorem eq_columnStrict (x : StrictWords n (partitionRow lam) (partitionRow lam.conjugate)) :
    x = columnStrict lam := Subtype.ext (Subtype.ext (columnWord_unique x.val.property x.property))

/-- The index set of the strict basis has cardinality one. -/
theorem card_columnStrict (lam : Nat.Partition n) :
    Fintype.card (StrictWords n (partitionRow lam) (partitionRow lam.conjugate)) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨columnStrict lam,eq_columnStrict⟩

/-- The sign quotient on M^λ itself has dimension one. -/
theorem finrank_column_sign (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (SignQuotient (partitionRow lam.conjugate)
      (permutationOperators n (partitionRow lam))) = 1 :=
  (finrank_permutation_sign (rows_total lam) (rows_total lam.conjugate)).trans
    (card_columnStrict lam)

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  {B : Module.Basis (ContentWords n (partitionRow lam)) K V}
  {U : Fin (n-1) → Module.End K V} {t : K} {w : ContentWords n (partitionRow lam)}

/-- A nonzero class forces the sorted representative to be the column word. -/
theorem IsWordAction.sort_column (h : IsWordAction B t U) (ht : 1 < n → 1+t ≠ 0)
    (hw : signClass (partitionRow lam.conjugate) U B w ≠ 0) :
    blockSort (partitionRow lam.conjugate) w = columnContent lam := by
  have hs : BlockStrict (partitionRow lam.conjugate)
      (blockSort (partitionRow lam.conjugate) w).val := by
    by_contra hn
    exact hw (h.class_zero ht (rows_total lam.conjugate) hn)
  exact Subtype.ext (columnWord_unique (blockSort _ w).property hs)

/-- Formula (71) in terms of the actual row reading permutations. -/
theorem IsWordAction.minimum_length (h : IsWordAction B t U) (ht : 1 < n → 1+t ≠ 0)
    (hw : signClass (partitionRow lam.conjugate) U B w ≠ 0) :
    ordinaryInversions (rowPermutation (columnWord lam)) ≤
      ordinaryInversions (rowPermutation w.val) := by
  rw [rowPermutation_inversions, rowPermutation_inversions]
  have hl := blockSort_length (partitionRow lam.conjugate) w
  rw [h.sort_column ht hw] at hl
  exact hl

/-- The class of b itself is nonzero. -/
theorem IsWordAction.column_ne_zero (h : IsWordAction B t U) (ht : 1 < n → 1+t ≠ 0) :
    signClass (partitionRow lam.conjugate) U B (columnContent lam) ≠ 0 := by
  have hn := (h.strictBasis ht (rows_total lam.conjugate)).ne_zero (columnStrict lam)
  rw [h.strictBasis_apply] at hn
  exact hn

end LeanSF.QtKostka
