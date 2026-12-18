module

public import Papers.QtKostka.RankDifference
public import Papers.QtKostka.OddRank

/-!
# The refined Schur formula

Use the actual oddness test of the manuscript. The rank here is the
image dimension of the sorting product, already computed independently
by the output filtration and the Specht decomposition.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- The multiplicity in the actual graded quotient is the number of odd fillings. -/
theorem exactOdd_card_multiplicity (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    (exactOdd lam μ d D).card = spechtMultiplicity (firstLayerAction μ D d) lam :=
  (exactOdd_card_rank lam μ d D).trans (partitionSortingMap_multiplicity lam μ D d)

/-- The actual Schur coordinate of the refined symmetric function. -/
theorem refinedFunction_repr_odd (R : Type*) [CommRing R]
    (lam μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) :
    (schurBasis R n).repr (refinedFunction R μ D d) lam =
      ((exactOdd lam μ d D).card : R) := by
  rw [refinedFunction_repr, exactOdd_card_multiplicity]

/-- Theorem 2.12, including all alphabets, with the faithful integer coefficient. -/
def RefinedSchur : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ),
    (∀ k, (specialize ℤ k (refinedFunction ℤ μ D d).val).val = refinedPolynomial ℤ μ D d k ∧
      (refinedPolynomial ℤ μ D d k).IsSymmetric) ∧
    ∀ lam : Nat.Partition n,
      (schurBasis ℤ n).repr (refinedFunction ℤ μ D d) lam =
        ((exactOdd lam μ d D).card : ℤ)

/-- The full refined statement. -/
theorem refinedSchur : RefinedSchur := by
  intro n μ D d
  exact ⟨(stableRefinedFrobenius n μ D d ℤ).2, fun lam => refinedFunction_repr_odd ℤ lam μ D d⟩

/-- Expanded stable equality for use in the two-parameter identity. -/
theorem refinedFunction_schur (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) :
    (refinedFunction R μ D d).val =
      ∑ lam : Nat.Partition n, ((exactOdd lam μ d D).card : R) • schur R lam := by
  rw [refinedFunction_eq_frobenius, frobenius]
  simp only [exactOdd_card_multiplicity]

end LeanSF.QtKostka
