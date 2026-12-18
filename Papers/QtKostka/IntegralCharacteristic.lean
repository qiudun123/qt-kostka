module

public import Papers.QtKostka.Frobenius

/-!
# Integral coefficients of the characteristic

Transfer a Schur coefficient through the integers. This uses
naturality of Jacobi--Trudi and injectivity only for the map from
integers to rationals, so it also applies in positive characteristic.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Reading a coefficient commutes with changing the coefficient ring of a Schur function. -/
theorem map_schur_coefficient {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (lam : Nat.Partition n) (a : Fin k →₀ ℕ) :
    f ((specialize R k (schur R lam)).val.coeff a) =
      (specialize S k (schur S lam)).val.coeff a := by
  rw [← MvPolynomial.coeff_map, ← specialize_mapCoefficients, mapCoefficients_schur]

/-- Integer and arbitrary ring version of the tableau coefficient identity. -/
theorem schur_coefficient_integral (R : Type*) [CommRing R] (lam : Nat.Partition n)
    (hα : IsWeakComposition n α) :
    (specialize R k (schur R lam)).val.coeff (alphabetExponent α) =
      (kostkaCount lam α : R) := by
  have hz : (specialize ℤ k (schur ℤ lam)).val.coeff (alphabetExponent α) =
      (kostkaCount lam α : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    change Int.castRingHom ℚ _ = Int.castRingHom ℚ _
    rw [map_schur_coefficient, map_natCast, coeff_specialize_schur ℚ lam hα]
  rw [← map_schur_coefficient (Int.castRingHom R), hz, map_natCast]

/-- The Frobenius characteristic has the corresponding integral coefficient. -/
theorem frobenius_coefficient_integral (R : Type*) [CommRing R]
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V] [Module.Finite (ColorField n) V]
    (ρ : TypeAHecke.Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (hα : IsWeakComposition n α) :
    (specialize R k (frobenius R ρ)).val.coeff (alphabetExponent α) =
      (Module.finrank (ColorField n) (moduleInvariants α (tau n) ρ) : R) := by
  rw [specialize_frobenius, MvPolynomial.coeff_sum, finrank_moduleInvariants ρ hα, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [MvPolynomial.coeff_smul, schur_coefficient_integral R lam hα, smul_eq_mul, Nat.cast_mul]

/-- Coefficients with the wrong total size vanish, regardless of the alphabet size. -/
theorem frobenius_coefficient_zero (R : Type*) [CommRing R]
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    (ρ : TypeAHecke.Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (hα : ¬ IsWeakComposition n α) :
    (specialize R k (frobenius R ρ)).val.coeff (alphabetExponent α) = 0 := by
  have hd : (alphabetExponent α).degree ≠ n := by
    rw [Finsupp.degree_eq_sum]
    exact hα
  rw [specialize_frobenius, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro lam _
  rw [MvPolynomial.coeff_smul, (specialize_isHomogeneous R
    (schur_isHomogeneous R lam) k).coeff_eq_zero hd, smul_zero]

end LeanSF.QtKostka
