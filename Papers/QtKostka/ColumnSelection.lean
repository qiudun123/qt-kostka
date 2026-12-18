module

public import Papers.QtKostka.IncidenceParity

/-!
# Independent color choices under the cost bound

Grouping a set of columns by uncolored index gives one coefficient
per exponent and type. Conversely all such coefficients can be realized
simultaneously using colors in the first two thirds of the cycle.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {S : Finset (TableColumn lam)} {s : ℤ}

/-- The two separate sets of allowed exponents, as a disjoint sum. -/
theorem lowIndices_disjSum (lam : Nat.Partition n) (s : ℤ) :
    lowIndices lam s = (lowAdmissible n (s-1) (onesContent n)).disjSum
      (lowAdmissible n s (partitionRow lam.conjugate)) := by
  ext a
  cases a with
  | inl e => rw [Finset.inl_mem_disjSum, lowIndices_left]
  | inr e => rw [Finset.inr_mem_disjSum, lowIndices_right]

/-- The coefficient computed by taking precisely the colors selected at one index. -/
noncomputable def columnCoefficient (S : Finset (TableColumn lam)) (a : ColumnIndex lam) :
    ColorField n :=
  ∑ z : Color n with (a,z) ∈ S, colorPower z

/-- A cost-admissible set gives zero at each index outside the cost bound. -/
theorem columnCoefficient_zero (hs : S ⊆ lowColumns lam s) {a : ColumnIndex lam}
    (ha : a ∉ lowIndices lam s) : columnCoefficient S a = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  exact (ha (Finset.mem_product.mp (hs (Finset.mem_filter.mp hz).2)).1).elim

/-- An arbitrary coefficient function on both kinds of allowed indices, realized by one set. -/
theorem realize_coefficients (lam : Nat.Partition n) (s : ℤ)
    (c : ColumnIndex lam → ColorField n) :
    ∃ S ⊆ lowColumns lam s, (∀ p ∈ S, p.2.val < 2 * colorBlock n) ∧
      ∀ a ∈ lowIndices lam s, columnCoefficient S a = c a := by
  obtain ⟨U, hU, hv⟩ := exists_column_selection (lowIndices lam s) c
  refine ⟨U, fun _ h => Finset.mem_product.mpr ⟨(hU _ h).1, Finset.mem_univ _⟩,
    fun _ h => (hU _ h).2, ?_⟩
  intro a ha
  rw [← hv a ha, columnCoefficient]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  exact congrArg (fun d : DecidablePred (fun z : Color n => (a,z) ∈ U) =>
    @Finset.filter (Color n) (fun z => (a,z) ∈ U) d Finset.univ) (Subsingleton.elim _ _)

/-- Regroup any column sum by uncolored index. -/
theorem sum_by_columnIndex {V : Type*} [AddCommMonoid V] [Module (ColorField n) V]
    (hs : S ⊆ lowColumns lam s) (v : ColumnIndex lam → V) :
    (∑ C ∈ S, colorPower C.2 • v C.1) =
      ∑ a ∈ lowIndices lam s, columnCoefficient S a • v a := by
  have he : (lowColumns lam s).filter (fun C => C ∈ S) = S := by
    ext C
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => hs h)
  conv_lhs => rw [← he]
  rw [Finset.sum_filter, lowColumns, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [columnCoefficient, Finset.sum_smul, Finset.sum_filter]

/-- Separate the two groups of summands while retaining their common selection. -/
theorem sum_by_columnType {V : Type*} [AddCommMonoid V] [Module (ColorField n) V]
    (hs : S ⊆ lowColumns lam s) (v : ColumnIndex lam → V) :
    (∑ C ∈ S, colorPower C.2 • v C.1) =
      (∑ e ∈ lowAdmissible n (s-1) (onesContent n),
        columnCoefficient S (.inl e) • v (.inl e)) +
      ∑ e ∈ lowAdmissible n s (partitionRow lam.conjugate),
        columnCoefficient S (.inr e) • v (.inr e) := by
  rw [sum_by_columnIndex hs, lowIndices_disjSum, Finset.sum_disjSum]

end LeanSF.QtKostka
