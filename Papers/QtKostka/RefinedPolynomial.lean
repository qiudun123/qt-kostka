module

public import Papers.QtKostka.GradedCount
public import SymmetricFunctions.Models.SignedAlphabets
public import SymmetricFunctions.Core.Hall

/-!
# The refined filling sum

Work on each finite alphabet. The word exponent is the one already
used for fundamental polynomials. The sum uses the original descent
set and degree and has no representation-theoretic input.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- The indexing set in Definition 2.11 on a finite alphabet. -/
noncomputable def refinedWords (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) :
    Finset (Fin n → Fin k) :=
  Finset.univ.filter fun w => descents μ w = D ∧ fillingDegree μ w = d

/-- Membership at the prescribed statistics. -/
theorem mem_refinedWords {D : Finset (Fin n)} {d : ℕ} {w : Fin n → Fin k} :
    w ∈ refinedWords μ D d k ↔ descents μ w = D ∧ fillingDegree μ w = d := by
  simp only [refinedWords, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Definition 2.11. Products are over the cells in the reading order. -/
noncomputable def refinedPolynomial (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) : MvPolynomial (Fin k) R :=
  ∑ w ∈ refinedWords μ D d k, ∏ i, MvPolynomial.X (w i)

/-- The polynomial vanishes outside the descent and degree bounds. -/
theorem refinedPolynomial_zero (R : Type*) [CommRing R] {D : Finset (Fin n)} {d : ℕ} (k : ℕ)
    (h : ¬ (D ⊆ descentDomain μ ∧ degreeShift μ D ≤ d ∧ d ≤ n.choose 2)) :
    refinedPolynomial R μ D d k = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨rfl,rfl⟩ := mem_refinedWords.mp hw
  exact (h ⟨(descents_subset μ w).1, degreeShift_le μ w, fillingDegree_le μ w⟩).elim

/-- A word contributes to the coefficient precisely when it has the requested content. -/
theorem wordExponent_eq_iff (w : Fin n → Fin k) :
    wordExponent w = alphabetExponent α ↔ HasContent α w := by
  rw [Finsupp.ext_iff]
  simp only [wordExponent_apply, alphabetExponent_apply, HasContent]

/-- Reindexing the content filter as a fiber of the original function space. -/
theorem card_refinedWords_filter (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℕ)
    (α : Fin k → ℕ) :
    ((refinedWords μ D d k).filter fun w => wordExponent w = alphabetExponent α).card =
      (exactContent μ d D α).card := by
  symm
  apply Finset.card_bij (fun w _ => w.val.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨mem_refinedWords.mpr ⟨w.property, (Finset.mem_filter.mp hw).2⟩,
      (wordExponent_eq_iff _).mpr w.val.property⟩
  · intro w _ v _ h
    exact Subtype.ext (Subtype.ext h)
  · intro w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨hD,hd⟩ := mem_refinedWords.mp hw
    exact ⟨⟨⟨w,(wordExponent_eq_iff _).mp he⟩,hD⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩

/-- Coefficient of the actual filling sum, valid even at an incorrect total degree. -/
theorem coeff_refinedPolynomial (R : Type*) [CommRing R] (μ : Nat.Partition n)
    (D : Finset (Fin n)) (d : ℕ) (α : Fin k → ℕ) :
    (refinedPolynomial R μ D d k).coeff (alphabetExponent α) =
      ((exactContent μ d D α).card : R) := by
  rw [refinedPolynomial, MvPolynomial.coeff_sum, ← card_refinedWords_filter]
  simp only [prod_X_eq_monomial, MvPolynomial.coeff_monomial, ← Finset.sum_filter,
    Finset.sum_const, nsmul_one]

end LeanSF.QtKostka
