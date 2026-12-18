module

public import Papers.QtKostka.PolynomialOrbit

/-!
# Reduction and coordinate reversal

The polynomial identity with its denominator cleared commutes with maps
of coefficient domains and with variable permutations. These give the
stated specialization from ℤ[t] and the reversal of the simple indices.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {i j : Fin n}

/-- Scalar change of the actual polynomial, even for a noninjective coefficient map. -/
theorem map_polynomialExchange {S : Type*} [CommRing S] [IsDomain S]
    (φ : R →+* S) (t : R) (hij : i ≠ j) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (polynomialExchange t hij p) =
      polynomialExchange (φ t) hij (MvPolynomial.map φ p) := by
  apply mul_left_cancel₀ (MarkedPolynomial.markDifference_ne_zero hij)
  rw [polynomialExchange_numerator]
  have h := congrArg (MvPolynomial.map φ) (polynomialExchange_numerator t hij p)
  simp only [map_mul, map_sub, map_one, map_X, map_add, map_C, map_rename] at h ⊢
  exact h

/-- Map the integer coefficients to the field of characteristic two and send t to τ. -/
noncomputable def reduceParameter (n : ℕ) : Polynomial ℤ →+* ColorField n :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (tau n)

/-- The parameter has the correct image. -/
theorem reduceParameter_X (n : ℕ) : reduceParameter n Polynomial.X = tau n := by
  simp [reduceParameter]

/-- The characteristic is genuinely reduced in this map. -/
theorem reduceParameter_two (n : ℕ) : reduceParameter n 2 = 0 := by
  let _ : CharP (ColorField n) 2 := colorField_charP n
  rw [show (2 : Polynomial ℤ) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]
  exact CharTwo.add_self_eq_zero _

/-- The reduction of each of the two operator families at the specified parameter. -/
theorem reduceParameter_operator (rev : Bool) (k : Fin (n - 1))
    (p : MvPolynomial (Fin n) (Polynomial ℤ)) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    MvPolynomial.map (reduceParameter n) (polynomialOperator n Polynomial.X rev k p) =
      polynomialOperator n (tau n) rev k (MvPolynomial.map (reduceParameter n) p) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only [polynomialOperator]
  rw [map_polynomialExchange, reduceParameter_X]

/-- Renaming the variables transports both indices of an ordered exchange. -/
theorem rename_polynomialExchange (σ : Equiv.Perm (Fin n)) (t : R) (hij : i ≠ j)
    (p : MvPolynomial (Fin n) R) :
    rename σ (polynomialExchange t hij p) =
      polynomialExchange t (σ.injective.ne hij) (rename σ p) := by
  apply mul_left_cancel₀ (MarkedPolynomial.markDifference_ne_zero (σ.injective.ne hij))
  rw [polynomialExchange_numerator]
  have h := congrArg (rename σ) (polynomialExchange_numerator t hij p)
  simp only [map_mul, map_sub, rename_X, map_add, rename_C, rename_rename] at h ⊢
  rw [σ.injective.swap_comp]
  exact h

/-- Reflecting the smaller letter of the reflected index gives the larger letter. -/
theorem rev_smallLetter (k : Fin (n - 1)) : (smallLetter k.rev).rev = largeLetter k := by
  apply Fin.ext
  simp only [smallLetter, largeLetter, Fin.val_rev]
  omega

/-- Reflecting the larger letter of the reflected index gives the smaller letter. -/
theorem rev_largeLetter (k : Fin (n - 1)) : (largeLetter k.rev).rev = smallLetter k := by
  apply Fin.ext
  simp only [smallLetter, largeLetter, Fin.val_rev]
  omega

/-- Reversing the variables takes the simple operator at n-i to the hatted operator at i. -/
theorem polynomialOperator_reversal (t : R) (k : Fin (n - 1)) (p : MvPolynomial (Fin n) R) :
    rename Fin.rev (polynomialOperator n t false k.rev p) =
      polynomialOperator n t true k (rename Fin.rev p) := by
  have h := rename_polynomialExchange Fin.revPerm t (smallLetter_lt k.rev).ne p
  change rename Fin.rev (polynomialExchange t (smallLetter_lt k.rev).ne p) =
    polynomialExchange t (show (smallLetter k.rev).rev ≠ (largeLetter k.rev).rev from
      Fin.revPerm.injective.ne (smallLetter_lt k.rev).ne) (rename Fin.rev p) at h
  simp only [rev_smallLetter, rev_largeLetter] at h
  exact h

end LeanSF.QtKostka
