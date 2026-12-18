module

public import Papers.QtKostka.IntegralCharacteristic
public import Papers.QtKostka.RefinedPolynomial

/-!
# Frobenius characteristic of a descent and degree layer

The direct sum formula for an arbitrary representation is combined with
the dimension of fixed classes of the quotient itself. Equality in every
finite alphabet identifies the entire stable sequence, including the
specializations where some Schur functions vanish.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- A wrong total size admits no words of the specified content. -/
theorem exactContent_empty (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ)
    (hα : ¬ IsWeakComposition n α) : exactContent μ d D α = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro w _
  exact hα w.val.property.total

/-- Equation (62) on every alphabet, including the empty alphabet. -/
theorem gradedFrobenius (R : Type*) [CommRing R] (μ : Nat.Partition n)
    (D : Finset (Fin n)) (d k : ℕ) :
    (specialize R k (frobenius R (firstLayerAction μ D d))).val =
      refinedPolynomial R μ D d k := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  apply MvPolynomial.ext
  intro a
  let α : Fin k → ℕ := fun i => a i
  have he : a = alphabetExponent α := Finsupp.ext fun _ => rfl
  rw [he, coeff_refinedPolynomial]
  by_cases hα : IsWeakComposition n α
  · rw [frobenius_coefficient_integral _ _ hα, finrank_firstLayerInvariants μ D d hα]
  · rw [frobenius_coefficient_zero _ _ hα, exactContent_empty _ _ _ hα,
      Finset.card_empty, Nat.cast_zero]

/-- The symmetry assertion follows on alphabets of any size. -/
theorem refinedPolynomial_symmetric (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) :
    (refinedPolynomial R μ D d k).IsSymmetric := by
  rw [← gradedFrobenius]
  exact (specialize R k (frobenius R (firstLayerAction μ D d))).property

/-- Theorem 4.12. Allowing every set of reading positions and every natural
degree also covers all the empty fibers. -/
def RefinedFrobenius : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) (R : Type*) [CommRing R]
    (k : ℕ), (specialize R k (frobenius R (firstLayerAction μ D d))).val =
      refinedPolynomial R μ D d k ∧ (refinedPolynomial R μ D d k).IsSymmetric

/-- Equality of the finite specializations and symmetry of the filling sum. -/
theorem refinedFrobenius : RefinedFrobenius := by
  intro n μ D d R _ k
  exact ⟨gradedFrobenius R μ D d k, refinedPolynomial_symmetric R μ D d k⟩

end LeanSF.QtKostka
