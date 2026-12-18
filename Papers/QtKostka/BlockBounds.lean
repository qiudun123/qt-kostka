module

public import Papers.QtKostka.BlockEvaluation
public import Papers.QtKostka.ContentMoment

/-!
# Equality in the two bounds for block invariants

The evaluation vectors furnish the lower bound. The first-position
argument furnishes the upper bound. Their sums agree by the calculation
of the first moment, which forces both inequalities to be equalities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The two invariant subspaces of the polynomial filtration coincide. -/
theorem polynomialInvariants_eq (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (d : ℤ) :
    blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d) =
      invariantPolynomials μ d α := by
  ext f
  rw [invariantPolynomials, mem_blockInvariants, mem_blockInvariants,
    blockFixed_iff_refinements μ hα, blockFixed_iff_refinements μ hα]

/-- Both inequalities in (53), over the actual finite field. -/
theorem blockBounds (μ : Nat.Partition n) (hα : IsWeakComposition n α) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (lowAdmissible n d α).card ≤ finrank (ColorField n) (invariantPolynomials μ d α) ∧
      finrank (ColorField n) (invariantPolynomials μ d α) ≤ (lowContent μ d α).card := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  constructor
  · have h := (blockVector_independent μ hα false d).fintype_card_le_finrank
    rw [Fintype.card_coe] at h
    exact h
  · rw [← card_contentFirst μ d hα]
    exact Finset.card_le_card (contentFirst_subset μ d α)

/-- The two outer counts are identical at every cutoff, even outside [0,N]. -/
theorem card_lowAdmissible (μ : Nat.Partition n) (hα : IsWeakComposition n α) (d : ℤ) :
    (lowAdmissible n d α).card = (lowContent μ d α).card := by
  by_cases hd : d < 0
  · have h (a : ℕ) : ¬ (a : ℤ) ≤ d := by omega
    simp only [lowAdmissible, lowContent, h, Finset.filter_false, Finset.card_empty]
  by_cases hn : (n.choose 2 : ℤ) < d
  · have he (e : Admissible n α) : (admissibleWeight e : ℤ) ≤ d :=
      (Int.ofNat_le.mpr (admissibleWeight_le hα e)).trans hn.le
    have hw (w : ContentWords n α) : (fillingDegree μ w.val : ℤ) ≤ d :=
      (Int.ofNat_le.mpr (fillingDegree_le μ w.val)).trans hn.le
    simp only [lowAdmissible, lowContent, he, hw, Finset.filter_true, Finset.card_univ,
      card_admissible_eq_words hα]
  have he : ∀ i : ℕ, i ≤ n.choose 2 →
      (lowAdmissible n i α).card ≤ (lowContent μ i α).card :=
    fun i _ => (blockBounds μ hα i).1.trans (blockBounds μ hα i).2
  have hc := lowAdmissible_card_of_le μ hα he d.toNat (by omega)
  rwa [Int.toNat_of_nonneg (not_lt.mp hd)] at hc

/-- The full set of first positions is the upper bound, with equality. -/
theorem contentFirst_eq (μ : Nat.Partition n) (hα : IsWeakComposition n α) (d : ℤ) :
    contentFirst μ d α = lowContent μ d α := by
  apply Finset.eq_of_subset_of_card_le (contentFirst_subset μ d α)
  rw [← card_lowAdmissible μ hα, card_contentFirst μ d hα]
  exact (blockBounds μ hα d).1

/-- The exact invariant dimension for either convention on the generators. -/
theorem finrank_polynomialInvariants (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n)
      (blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d)) =
      (lowAdmissible n d α).card := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [polynomialInvariants_eq μ hα, ← card_contentFirst μ d hα, contentFirst_eq μ hα,
    card_lowAdmissible μ hα]

/-- The exact first positions on a descent fiber in word coordinates, formula (51). -/
theorem contentFirstOnFiber_eq (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (d : ℤ) (D : Finset (Fin n)) :
    contentFirstOnFiber μ d D α =
      Finset.univ.filter (fun w : ContentFiber μ α D => (fillingDegree μ w.val.val : ℤ) ≤ d) := by
  ext w
  rw [contentFirstOnFiber_iff, contentFirst_eq μ hα, lowContent]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end LeanSF.QtKostka
