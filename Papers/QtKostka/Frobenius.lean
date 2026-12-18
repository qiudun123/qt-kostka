module

public import Papers.QtKostka.InvariantCopies

/-!
# The Frobenius characteristic

The coefficient ring for symmetric functions is independent of the
finite field of the representation. In particular, integer dimensions
are read in characteristic zero without reduction modulo two.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}
    {k : ℕ} {α : Fin k → ℕ}

/-- Definition 4.10, weighted by actual Specht multiplicities. -/
noncomputable def frobenius (R : Type*) [CommRing R]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    SymmetricFunction R :=
  ∑ lam, (spechtMultiplicity ρ lam : R) • schur R lam

/-- Each actual Specht module gives its Schur function. -/
theorem frobenius_specht (R : Type*) [CommRing R] (lam : Nat.Partition n) :
    frobenius R (spechtAction lam) = schur R lam := by
  simp [frobenius, spechtMultiplicity_self]

/-- Read the finite-alphabet polynomial as a sum before extracting coefficients. -/
theorem specialize_frobenius (R : Type*) [CommRing R] (k : ℕ)
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    (specialize R k (frobenius R ρ)).val =
      ∑ lam, (spechtMultiplicity ρ lam : R) • (specialize R k (schur R lam)).val := by
  let φ := (MvPolynomial.symmetricSubalgebra (Fin k) R).val.comp (specialize R k)
  change φ (∑ lam, (spechtMultiplicity ρ lam : R) • schur R lam) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro lam _
  exact map_smul φ _ _

/-- The ordinary monomial coefficient of the stable characteristic. -/
theorem coeff_frobenius (R : Type*) [CommRing R] [Algebra ℚ R]
    [Module.Finite (ColorField n) V]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (hα : IsWeakComposition n α) :
    (specialize R k (frobenius R ρ)).val.coeff (alphabetExponent α) =
      (Module.finrank (ColorField n) (moduleInvariants α (tau n) ρ) : R) := by
  rw [specialize_frobenius, MvPolynomial.coeff_sum, finrank_moduleInvariants ρ hα, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [MvPolynomial.coeff_smul, coeff_specialize_schur R lam hα, smul_eq_mul, Nat.cast_mul]

/-- Lemma 4.11 for arbitrary finite-dimensional representations, with the specified
Specht case separately recorded. -/
def FrobeniusInvariants : Prop :=
  ∀ (n k : ℕ) (α : Fin k → ℕ), IsWeakComposition n α →
    (∀ (R : Type*) [CommRing R] [Algebra ℚ R] (V : Type*) [AddCommGroup V]
      [Module (ColorField n) V] [Module.Finite (ColorField n) V]
      (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V),
      (specialize R k (frobenius R ρ)).val.coeff (alphabetExponent α) =
        (Module.finrank (ColorField n) (moduleInvariants α (tau n) ρ) : R)) ∧
    ∀ lam : Nat.Partition n,
      Module.finrank (ColorField n) (moduleInvariants α (tau n) (spechtAction lam)) =
        kostkaCount lam α

/-- Invariants give every coefficient, including compositions with zero parts. -/
theorem frobeniusInvariants : FrobeniusInvariants := by
  intro n k α hα
  exact ⟨fun R _ _ _ _ _ _ ρ => coeff_frobenius R ρ hα, fun lam => finrank_spechtInvariants lam hα⟩

end LeanSF.QtKostka
