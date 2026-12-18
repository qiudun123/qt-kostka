module

public import Papers.QtKostka.ElementaryCoefficient

/-!
# Counting terms in the elementary product by tableaux

The two calculations of the sign quotient give the same content
multiplicities as the increasing-block expansion. Varying the content
identifies the stable Schur expansion in every coefficient ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Incorrect total content gives zero on both sides. -/
theorem card_strictWords_general (hβ : IsWeakComposition n β) (α : Fin k → ℕ) :
    Fintype.card (StrictWords n α β) =
      ∑ ν : Nat.Partition n, kostkaCount ν α * kostkaCount ν.conjugate β := by
  by_cases hα : IsWeakComposition n α
  · exact card_strictWords_sum hα hβ
  have he : IsEmpty (StrictWords n α β) := ⟨fun w => hα w.val.property.total⟩
  simp only [Fintype.card_eq_zero, kostkaCount_wrong_total _ hα, zero_mul, Finset.sum_const_zero]

/-- The Schur expansion in the elementary version of the Young rule. -/
theorem elementary_prod_schur (R : Type*) [CommRing R] (hβ : IsWeakComposition n β) :
    (∏ i, elementary R (β i)) =
      ∑ lam : Nat.Partition n, (kostkaCount lam.conjugate β : R) • schur R lam := by
  apply (eq_iff_specialize R _ _).mpr
  intro k
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  let α : Fin k → ℕ := fun i => a i
  have he : a = alphabetExponent α := Finsupp.ext fun _ => rfl
  rw [he, coeff_prod_elementary R hβ, card_strictWords_general hβ α, Nat.cast_sum]
  let φ := (MvPolynomial.symmetricSubalgebra (Fin k) R).val.comp (specialize R k)
  change _ = (φ (∑ lam : Nat.Partition n, (kostkaCount lam.conjugate β : R) •
    schur R lam)).coeff _
  rw [map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, Nat.cast_mul, mul_comm]
  exact congrArg _ (schur_coefficient_all R lam α).symm

end LeanSF.QtKostka
