module

public import Papers.QtKostka.NumberBoxes

/-!
# The Schur function as a sum over all semistandard fillings

Recover the finite generating function on all alphabets from the
integer tableau coefficient formula. The comparison includes monomials
whose degree differs from the number of boxes.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- The fiber of the monomial map at the specified content has exactly the Kostka count. -/
theorem allSSYT_filter_card (lam : Nat.Partition n) (α : Fin k → ℕ) :
    (Finset.univ.filter fun v : AllSSYT lam k => wordExponent v.val = alphabetExponent α).card =
      kostkaCount lam α := by
  rw [kostkaCount, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun w _ => (⟨w.val.val,w.property⟩ : AllSSYT lam k))
  · intro w _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (wordExponent_eq_iff _).mpr w.val.property⟩
  · intro u _ v _ h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : AllSSYT lam k => w.val) h))
  · intro v hv
    exact ⟨⟨⟨v.val,(wordExponent_eq_iff _).mp (Finset.mem_filter.mp hv).2⟩,v.property⟩,
      Finset.mem_univ _,rfl⟩

/-- If no such composition exists, no tableau can have this vector of counts. -/
theorem kostkaCount_wrong_total (lam : Nat.Partition n) (hα : ¬ IsWeakComposition n α) :
    kostkaCount lam α = 0 := by
  let _ : IsEmpty (SSYT lam α) := ⟨fun w => hα w.val.property.total⟩
  exact Fintype.card_eq_zero

/-- Coefficients of every total degree. -/
theorem schur_coefficient_all (R : Type*) [CommRing R] (lam : Nat.Partition n)
    (α : Fin k → ℕ) :
    (specialize R k (schur R lam)).val.coeff (alphabetExponent α) =
      (kostkaCount lam α : R) := by
  by_cases hα : IsWeakComposition n α
  · exact schur_coefficient_integral R lam hα
  rw [kostkaCount_wrong_total lam hα, Nat.cast_zero]
  apply (specialize_isHomogeneous R (schur_isHomogeneous R lam) k).coeff_eq_zero
  rw [Finsupp.degree_eq_sum]
  exact hα

/-- All semistandard fillings give the stable Schur function in k variables. -/
theorem specialize_schur_tableaux (R : Type*) [CommRing R] (lam : Nat.Partition n) (k : ℕ) :
    (specialize R k (schur R lam)).val =
      ∑ w : AllSSYT lam k, ∏ i, MvPolynomial.X (w.val i) := by
  apply MvPolynomial.ext
  intro a
  let α : Fin k → ℕ := fun i => a i
  have he : a = alphabetExponent α := Finsupp.ext fun _ => rfl
  rw [he, schur_coefficient_all, ← allSSYT_filter_card, MvPolynomial.coeff_sum]
  simp only [prod_X_eq_monomial, MvPolynomial.coeff_monomial, ← Finset.sum_filter,
    Finset.sum_const, nsmul_one]

end LeanSF.QtKostka
