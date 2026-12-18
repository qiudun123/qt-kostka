module

public import Papers.QtKostka.ElementaryWords

/-!
# Coefficients of an elementary product

Impose a content after the expansion by increasing blocks, so the
coefficient is the dimension of the same strict-word space used by
the sign quotient, including the case of an incorrect total degree.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Count the words of prescribed content in the increasing-block expansion. -/
theorem strict_filter_card (n : ℕ) (α : Fin k → ℕ) (β : Fin l → ℕ) :
    (Finset.univ.filter fun v : {w : Fin n → Fin k // BlockStrict β w} =>
      wordExponent v.val = alphabetExponent α).card = Fintype.card (StrictWords n α β) := by
  rw [← Finset.card_univ]
  symm
  apply Finset.card_bij
    (fun w _ => (⟨w.val.val,w.property⟩ : {v : Fin n → Fin k // BlockStrict β v}))
  · intro w _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (wordExponent_eq_iff _).mpr w.val.property⟩
  · intro u _ v _ h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : {v : Fin n → Fin k // BlockStrict β v} => w.val) h))
  · intro v hv
    exact ⟨⟨⟨v.val,(wordExponent_eq_iff _).mp (Finset.mem_filter.mp hv).2⟩,v.property⟩,
      Finset.mem_univ _,rfl⟩

/-- Monomial coefficient used in the proof of Lemma 5.2. -/
theorem coeff_prod_elementary (R : Type*) [CommRing R] (hβ : IsWeakComposition n β)
    (α : Fin k → ℕ) :
    (specialize R k (∏ a, elementary R (β a))).val.coeff (alphabetExponent α) =
      (Fintype.card (StrictWords n α β) : R) := by
  have he : (specialize R k (∏ a, elementary R (β a))).val =
      ∏ a, MvPolynomial.esymm (Fin k) R (β a) := by
    change ((MvPolynomial.symmetricSubalgebra (Fin k) R).val.comp (specialize R k))
      (∏ a, elementary R (β a)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro a _
    change (specialize R k (elementary R (β a))).val = _
    rw [specialize_elementary]
    rfl
  rw [he, prod_esymm_strict R hβ, ← strict_filter_card, MvPolynomial.coeff_sum]
  simp only [prod_X_eq_monomial, MvPolynomial.coeff_monomial, ← Finset.sum_filter,
    Finset.sum_const, nsmul_one]

end LeanSF.QtKostka
