module

public import Papers.QtKostka.OddFormula
public import Papers.QtKostka.RowMoment

/-!
# The unmodified Kostka normalization

Only t is inverted. The substitution takes place on a polynomial
representing the independent Schur coordinate. Reversing the t exponents
is exact, and yields both a natural and an integral polynomial.
-/

@[expose] public section

namespace LeanSF.QtKostka

open CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The unique natural polynomial lifting the modified coordinate. -/
noncomputable def modifiedPolynomial (lam μ : Nat.Partition n) : NaturalParameterPolynomial :=
  (kostkaPositivity n lam μ).exists.choose

/-- This lift agrees with the polynomial obtained by enumerating the odd words. -/
theorem modifiedPolynomial_eq (lam μ : Nat.Partition n) :
    modifiedPolynomial lam μ = oddPolynomial lam μ :=
  naturalParameterEmbedding_injective
    ((kostkaPositivity n lam μ).exists.choose_spec.trans (oddPolynomial_spec lam μ).symm)

/-- Macdonald's original K, applying the inversion in the second parameter only. -/
noncomputable def originalKostka (lam μ : Nat.Partition n) : RationalFunction :=
  t ^ rowMoment μ * MvPolynomial.eval₂Hom (Nat.castRingHom RationalFunction)
    ![q, t⁻¹] (modifiedPolynomial lam μ)

/-- The normalization is independent of the choice of polynomial representative. -/
theorem originalKostka_value (lam μ : Nat.Partition n) (p : NaturalParameterPolynomial)
    (h : naturalParameterEmbedding p = modifiedKostka lam μ) :
    originalKostka lam μ = t ^ rowMoment μ *
      MvPolynomial.eval₂Hom (Nat.castRingHom RationalFunction) ![q, t⁻¹] p := by
  rw [originalKostka, modifiedPolynomial_eq,
    naturalParameterEmbedding_injective (h.trans (oddPolynomial_spec lam μ).symm)]

/-- The subtraction in the exponent comes from ordinary division by a unit. -/
theorem reverse_power {m e : ℕ} (he : e ≤ m) (x : RationalFunction) :
    t ^ m * (x * (t⁻¹) ^ e) = x * t ^ (m-e) := by
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [inv_pow, mul_left_comm, ← pow_sub₀ _ ht he]

/-- The original coordinate has an expression with the complementary t exponent. -/
theorem originalKostka_sum (lam μ : Nat.Partition n) :
    originalKostka lam μ =
      ∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ (rowMoment μ - majorIndex μ w.val) := by
  rw [originalKostka, modifiedPolynomial_eq, oddPolynomial, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  exact reverse_power (majorIndex_le_rowMoment μ w.val) _

/-- Nonnegative coefficients also hold in the old convention. -/
theorem originalKostka_positive (lam μ : Nat.Partition n) :
    ∃! p : NaturalParameterPolynomial, naturalParameterEmbedding p = originalKostka lam μ := by
  let p : NaturalParameterPolynomial := ∑ w ∈ oddWords lam μ, MvPolynomial.X 0 ^ inversion μ w.val *
    MvPolynomial.X 1 ^ (rowMoment μ - majorIndex μ w.val)
  have hp : naturalParameterEmbedding p = originalKostka lam μ := by
    rw [originalKostka_sum]
    simp only [p, map_sum, map_mul, map_pow, naturalParameterEmbedding_X, q, t]
  exact ⟨p,hp,fun _ h => naturalParameterEmbedding_injective (h.trans hp.symm)⟩

/-- The integer polynomial assertion for the rational-function coordinate. -/
theorem originalKostka_integral (lam μ : Nat.Partition n) :
    ∃ p : MvPolynomial (Fin 2) ℤ, algebraMap ParameterPolynomial RationalFunction
      (MvPolynomial.map (Int.castRingHom ℚ) p) = originalKostka lam μ := by
  obtain ⟨p,hp⟩ := (originalKostka_positive lam μ).exists
  refine ⟨MvPolynomial.map (Nat.castRingHom ℤ) p, ?_⟩
  have h : (Int.castRingHom ℚ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℚ :=
    Subsingleton.elim _ _
  rw [MvPolynomial.map_map, h]
  exact hp

end LeanSF.QtKostka
