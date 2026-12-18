module

public import Papers.QtKostka.SpechtRanks

/-!
# Sorting on a single Specht module

The two Kostka numbers have disjoint support off the diagonal.
In the inducing module the only possible surviving summand is thus
the summand of the same shape, and it has multiplicity one.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Comparing an arbitrary pair of weak compositions counts the strict words. -/
theorem card_strictWords_sum {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    (hα : IsWeakComposition n α) (hβ : IsWeakComposition n β) :
    Fintype.card (StrictWords n α β) =
      ∑ ν : Nat.Partition n, kostkaCount ν α * kostkaCount ν.conjugate β := by
  obtain ⟨e, he⟩ := youngRule hα
  exact (finrank_permutation_sign hα hβ).symm.trans
    (signDimension_copies (ρ := inducedAction n α (tau n)) (e := e) he hβ)

/-- The sum used in the second part of the proof of Theorem 5.4. -/
theorem kostka_conjugate_sum (lam : Nat.Partition n) :
    (∑ ν : Nat.Partition n, kostkaCount ν (partitionRow lam) *
      kostkaCount ν.conjugate (partitionRow lam.conjugate)) = 1 :=
  (card_strictWords_sum (rows_total lam) (rows_total lam.conjugate)).symm.trans
    (card_columnStrict lam)

/-- Complementary support follows also directly from the two dominance tests. -/
theorem kostka_conjugate_product (lam μ : Nat.Partition n) :
    kostkaCount μ (partitionRow lam) * kostkaCount μ.conjugate (partitionRow lam.conjugate) =
      if μ = lam then 1 else 0 := by
  by_cases he : μ = lam
  · subst μ
    rw [ite_eq_left rfl, kostkaCount_self, kostkaCount_self, one_mul]
  rw [ite_eq_right he]
  by_contra hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  exact he (partitionDominanceLE_antisymm
    ((partitionDominanceLE_conjugate_iff μ lam).mpr (kostkaCount_dominance hb))
    (kostkaCount_dominance ha))

/-- The two actual dimensions have product equal to the Kronecker delta. -/
theorem specht_dimension_product (lam μ : Nat.Partition n) :
    finrank (ColorField n) (fixedSpace (partitionRow lam) (tau n) (spechtOperators μ)) *
    finrank (ColorField n) (SignQuotient (partitionRow lam.conjugate) (spechtOperators μ)) =
      if μ = lam then 1 else 0 := by
  change finrank (ColorField n) (moduleInvariants (partitionRow lam) (tau n) (spechtAction μ)) *
    _ = _
  rw [finrank_spechtInvariants μ (rows_total lam), twoKostka n lam μ]
  exact kostka_conjugate_product lam μ

/-- Sorting has zero image on every Specht module of a different shape. -/
theorem sortingRank_off (hne : μ ≠ lam) :
    finrank (ColorField n) (LinearMap.range
      (partitionSortingMap lam (tau n) (spechtOperators μ))) = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ := finite_specht μ
  have h := specht_dimension_product lam μ
  rw [ite_eq_right hne, mul_eq_zero] at h
  apply Nat.eq_zero_of_le_zero
  rcases h with h | h
  · exact (LinearMap.finrank_range_le _).trans h.le
  · exact (Submodule.finrank_le _).trans h.le

/-- The generator product gives the zero map on all off-diagonal summands. -/
theorem sortingMap_off (hne : μ ≠ lam) :
    partitionSortingMap lam (tau n) (spechtOperators μ) = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ := finite_specht μ
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (sortingRank_off hne))

end LeanSF.QtKostka
