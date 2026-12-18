module

public import Papers.QtKostka.ExchangeFamily

/-!
# Adjoint exchanges in characteristic two

In the sum of the two pairings, the off-diagonal terms agree after
reindexing and therefore cancel. Separation is needed in evaluating the
sum of the two diagonal coefficients.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {K : Type*} [Field K]

/-- The change of variable for the off-diagonal terms in Proposition 4.3. -/
theorem sum_switched (t : K) (x : Fin n → K) (i j : Fin n)
    (f g : StandardWord n → K) :
    (∑ T, moveWeight t (wordCoordinates x T i) (wordCoordinates x T j) *
      f (switchLetters i j T) * g T) =
    ∑ T, f T * (moveWeight t (wordCoordinates x T j) (wordCoordinates x T i) *
      g (switchLetters j i T)) := by
  let σ : Equiv.Perm (StandardWord n) :=
    ⟨switchLetters i j, switchLetters i j, switchLetters_twice i j, switchLetters_twice i j⟩
  apply Fintype.sum_equiv σ
  intro T
  have he : switchLetters j i = switchLetters i j := by
    unfold switchLetters
    rw [Equiv.swap_comm j i]
  simp only [he, σ, Equiv.coe_fn_mk, wordCoordinates_switch, Equiv.swap_apply_left,
    Equiv.swap_apply_right, switchLetters_twice]
  ring

/-- Pairing identity for either ordered pair of letters. -/
theorem orbitExchange_adjoint [CharP K 2] (t : K) {x : Fin n → K}
    (hx : Function.Injective x) {i j : Fin n} (hij : i ≠ j) (f g : StandardWord n → K) :
    pairing K _ (orbitExchange t x i j f) g + pairing K _ f (orbitExchange t x j i g) =
      (t - 1) * pairing K _ f g := by
  simp only [pairing_apply, orbitExchange_apply, exchange, add_mul, mul_add, Finset.sum_add_distrib]
  rw [sum_switched t x i j, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [stay_reverse t ((wordCoordinates_injective hx T).ne hij)]
  ring

/-- Equation (42) on the full set of standard fillings. -/
theorem fillingOperator_adjoint (μ : Nat.Partition n) (i : Fin (n - 1))
    (f g : StandardWord n → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ (fillingOperator μ false i f) g +
      pairing (ColorField n) _ f (fillingOperator μ true i g) =
      (tau n - 1) * pairing (ColorField n) _ f g := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  have hx : Function.Injective (readingValues μ) :=
    (boxValue_injective μ).comp (reading μ).injective
  exact orbitExchange_adjoint (tau n) hx (smallLetter_lt i).ne f g

end LeanSF.QtKostka
