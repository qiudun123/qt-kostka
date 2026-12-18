module

public import Papers.QtKostka.RefinedFrobenius
public import SymmetricFunctions.Core.Algebra

/-!
# The stable refined symmetric function

Start from the word sum on n letters and the inverse homogeneous
specialization map. The characteristic identity proves that the same
stable function realizes the word sum on all smaller and larger alphabets.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Each word has total degree the number of cells, independently of its statistics. -/
theorem fillingWordExponent_degree (w : Fin n → Fin k) :
    (wordExponent w).degree = n := by
  rw [Finsupp.degree_eq_sum]
  have h : HasContent (fun i => wordExponent w i) w := fun i => (wordExponent_apply w i).symm
  exact h.total

/-- Homogeneity of the filling polynomial follows term by term. -/
theorem refinedPolynomial_homogeneous (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) :
    (refinedPolynomial R μ D d k).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro w _
  rw [prod_X_eq_monomial]
  exact MvPolynomial.isHomogeneous_monomial 1 (fillingWordExponent_degree w)

/-- The stable object from Definition 2.11 constructed from the direct filling sum. -/
noncomputable def refinedFunction (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) : homogeneousSubmodule R n :=
  (homogeneousSpecializationEquiv R n n le_rfl).symm
    ⟨⟨refinedPolynomial R μ D d n, refinedPolynomial_symmetric R μ D d n⟩,
      refinedPolynomial_homogeneous R μ D d n⟩

/-- The expansion using the actual Schur basis and the actual quotient action. -/
theorem refinedFunction_expansion (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) :
    refinedFunction R μ D d =
      ∑ lam, (spechtMultiplicity (firstLayerAction μ D d) lam : R) • schurBasis R n lam := by
  apply (homogeneousSpecializationEquiv R n n le_rfl).injective
  rw [refinedFunction, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [homogeneousSpecializationEquiv_apply]
  have he : (∑ lam, (spechtMultiplicity (firstLayerAction μ D d) lam : R) •
      schurBasis R n lam).val = frobenius R (firstLayerAction μ D d) := by
    change (homogeneousSubmodule R n).subtype (∑ lam,
      (spechtMultiplicity (firstLayerAction μ D d) lam : R) • schurBasis R n lam) = _
    simp only [map_sum, map_smul, Submodule.subtype_apply, schurBasis_coe, frobenius]
  rw [he]
  exact (gradedFrobenius R μ D d n).symm

/-- The stable identity in Equation (62). -/
theorem refinedFunction_eq_frobenius (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) :
    (refinedFunction R μ D d).val = frobenius R (firstLayerAction μ D d) := by
  simpa only [map_sum, map_smul, Submodule.subtype_apply, schurBasis_coe, frobenius] using
    congrArg (homogeneousSubmodule R n).subtype (refinedFunction_expansion R μ D d)

/-- The compatibility with Definition 2.11 holds for every number of variables. -/
theorem specialize_refinedFunction (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) :
    (specialize R k (refinedFunction R μ D d).val).val = refinedPolynomial R μ D d k := by
  rw [refinedFunction_eq_frobenius, gradedFrobenius]

/-- The stable Schur coefficient is the Specht multiplicity, over any coefficient ring. -/
theorem refinedFunction_repr (R : Type*) [CommRing R]
    (lam μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) :
    (schurBasis R n).repr (refinedFunction R μ D d) lam =
      (spechtMultiplicity (firstLayerAction μ D d) lam : R) := by
  rw [refinedFunction_expansion]
  simp [map_sum, map_smul, Finsupp.finsetSum_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The stable form of Theorem 4.12 together with the interpretation on all alphabets. -/
def StableRefinedFrobenius : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ) (R : Type*) [CommRing R],
    frobenius R (firstLayerAction μ D d) = (refinedFunction R μ D d).val ∧
      ∀ k, (specialize R k (refinedFunction R μ D d).val).val = refinedPolynomial R μ D d k ∧
        (refinedPolynomial R μ D d k).IsSymmetric

/-- All three assertions concern the same stable symmetric function. -/
theorem stableRefinedFrobenius : StableRefinedFrobenius := by
  intro n μ D d R _
  exact ⟨(refinedFunction_eq_frobenius R μ D d).symm, fun k =>
    ⟨specialize_refinedFunction R μ D d k, refinedPolynomial_symmetric R μ D d k⟩⟩

end LeanSF.QtKostka
