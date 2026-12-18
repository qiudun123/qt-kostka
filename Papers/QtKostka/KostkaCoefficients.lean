module

public import Papers.QtKostka.KostkaSchur

/-!
# Ordinary Kostka coefficients

Formula (57) compares the fixed finite alphabet with the stable Schur
function. It needs no lower bound on alphabet size. Both directions
use proved identities for the ordinary Hall form.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {α : Fin k → ℕ}

/-- The ordinary Kostka number in the Hall form, for the actual tableau set. -/
theorem hallForm_kostkaCount (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    hallForm R (schur R lam) (∏ i, complete R (α i)) = (kostkaCount lam α : R) := by
  rw [complete_prod_schur R hα, map_sum]
  simp [map_smul, hallForm_schur_schur]

/-- Monomial coefficients after specializing the stable Schur function. -/
theorem coeff_specialize_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    (specialize R k (schur R lam)).val.coeff (alphabetExponent α) =
      (kostkaCount lam α : R) := by
  rw [← hallForm_complete_finprod, (hallForm_isSymm R).eq]
  exact hallForm_kostkaCount R lam hα

/-- Equation (57), with the coefficient taken in the specified finite alphabet. -/
theorem ordinaryKostka (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    (Fintype.card (SSYT lam α) : R) =
      (finiteSchur R k lam).coeff (alphabetExponent α) := by
  rw [← specialize_schur]
  exact (coeff_specialize_schur R lam hα).symm

/-- The product of n copies of the degree-one complete function on the Schur side. -/
theorem complete_one_schur (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    complete R 1 ^ n =
      ∑ lam : Nat.Partition n, (Fintype.card (SYT lam) : R) • schur R lam := by
  have he := complete_prod_schur R (onesContent_total n)
  simp only [kostkaCount_ones] at he
  simpa only [onesContent, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using he

end LeanSF.QtKostka
