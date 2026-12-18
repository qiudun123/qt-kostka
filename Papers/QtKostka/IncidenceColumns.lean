module

public import Papers.QtKostka.IncidenceSteps

/-!
# Columns, costs and the lists before discarding

Columns form a finite set. The two summands represent the two distinct
types, so even coinciding exponents and colors have independent choices
when their types differ.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {lam : Nat.Partition n} {s : ℤ}

/-- Both kinds of uncolored column indices in Definition 2.6. -/
abbrev ColumnIndex (lam : Nat.Partition n) :=
  Admissible n (onesContent n) ⊕ Admissible n (partitionRow lam.conjugate)

/-- The full type, exponent and color of one column. -/
abbrev TableColumn (lam : Nat.Partition n) := ColumnIndex lam × Color n

/-- Costs of L and U, independent of the coloring. -/
def indexCost : ColumnIndex lam → ℕ
  | .inl e => 1 + admissibleWeight e
  | .inr e => admissibleWeight e

/-- Cost of a column, including its type and its color. -/
def columnCost (C : TableColumn lam) : ℕ := indexCost C.1

/-- Uncolored indices within a specified integer cutoff. -/
noncomputable def lowIndices (lam : Nat.Partition n) (s : ℤ) : Finset (ColumnIndex lam) :=
  Finset.univ.filter fun a => (indexCost a : ℤ) ≤ s

/-- The actual set of columns of cost at most s, including all colors. -/
noncomputable def lowColumns (lam : Nat.Partition n) (s : ℤ) : Finset (TableColumn lam) :=
  lowIndices lam s ×ˢ Finset.univ

/-- The cost test on a single column. -/
theorem mem_lowColumns {C : TableColumn lam} :
    C ∈ lowColumns lam s ↔ (columnCost C : ℤ) ≤ s := by
  simp only [lowColumns, Finset.mem_product, lowIndices, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true, columnCost]

/-- The cutoff on an uncolored index. -/
theorem mem_lowIndices {a : ColumnIndex lam} :
    a ∈ lowIndices lam s ↔ (indexCost a : ℤ) ≤ s := by
  rw [lowIndices, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- The lower cutoff for the L indices. -/
theorem lowIndices_left (e : Admissible n (onesContent n)) :
    Sum.inl e ∈ lowIndices lam s ↔ e ∈ lowAdmissible n (s-1) (onesContent n) := by
  rw [mem_lowIndices, indexCost, lowAdmissible, Finset.mem_filter,
    and_iff_right (Finset.mem_univ _)]
  omega

/-- The upper cutoff for the U indices. -/
theorem lowIndices_right (e : Admissible n (partitionRow lam.conjugate)) :
    Sum.inr e ∈ lowIndices lam s ↔ e ∈ lowAdmissible n s (partitionRow lam.conjugate) := by
  rw [mem_lowIndices, indexCost, lowAdmissible, Finset.mem_filter,
    and_iff_right (Finset.mem_univ _)]

/-- There are no L columns at cutoff zero. -/
theorem no_lowerColumn_zero (lam : Nat.Partition n) (e : Admissible n (onesContent n))
    (z : Color n) : (Sum.inl e, z) ∉ lowColumns lam 0 := by
  rw [mem_lowColumns]
  simp only [columnCost, indexCost, Nat.cast_add, Nat.cast_one]
  omega

/-- The multiset used for O rows, including the one-term L rule. -/
noncomputable def columnTerms : TableColumn lam → List (ColoredTerm n)
  | (.inl e, z) => [(artinPowers e.val, z)]
  | (.inr e, z) => upperTerms lam e z

/-- For type L, evaluation before discarding is a single ordinary monomial. -/
theorem columnTerms_left (lam μ : Nat.Partition n) (e : Admissible n (onesContent n))
    (z : Color n) :
    termValue μ (columnTerms (lam := lam) (.inl e,z)) =
      colorPower z • blockValue μ e := by
  funext T
  simp only [termValue, columnTerms, List.map_singleton, List.sum_singleton, Pi.smul_apply,
    smul_eq_mul, coloredBlock_ones]

/-- For type U, Steps 1 through 3 are used in full. -/
theorem columnTerms_right (e : Admissible n (partitionRow lam.conjugate)) (z : Color n) :
    columnTerms (lam := lam) (.inr e,z) =
      (sortingSteps lam).reverse.foldl (fun qs i => qs.flatMap (exchangeOutputs i))
        (initialTerms e z) :=
  exchangePass_reverse _ _

end LeanSF.QtKostka
