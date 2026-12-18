module

public import Papers.QtKostka.ExchangeIteration
public import Papers.QtKostka.PolynomialOrbit
import Mathlib.Tactic.LinearCombination

/-!
# The opposite product before evaluation

Work with independent variables throughout. Equal contributions occur once
per occurrence in the output list, even when they cancel in characteristic two.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ}

/-- One pair interpreted in the polynomial ring. -/
noncomputable def colorTermPolynomial (e : Fin n → ℕ) (z : Color n) :
    MvPolynomial (Fin n) (ColorField n) :=
  C (colorPower z) * ∏ a, X a ^ e a

/-- Sum of the polynomial contributions, retaining repetitions in the list. -/
noncomputable def listPolynomial (ps : List (ColoredTerm n)) :
    MvPolynomial (Fin n) (ColorField n) :=
  (ps.map fun p => colorTermPolynomial p.1 p.2).sum

/-- Product of all powers except the two affected by the exchange. -/
noncomputable def outsidePolynomial (i : Fin (n-1))
    (e : Fin n → ℕ) : MvPolynomial (Fin n) (ColorField n) :=
  ∏ j ∈ (Finset.univ.erase (smallLetter i)).erase (largeLetter i), X j ^ e j

/-- The outside product depends only on the unaffected exponents. -/
theorem outsidePolynomial_congr (i : Fin (n-1))
    {e f : Fin n → ℕ}
    (h : ∀ a, a ≠ smallLetter i → a ≠ largeLetter i → f a = e a) :
    outsidePolynomial i f = outsidePolynomial i e := by
  apply Finset.prod_congr rfl
  intro a ha
  obtain ⟨hb, he⟩ := Finset.mem_erase.mp ha
  rw [h a (Finset.mem_erase.mp he).1 hb]

/-- Extract both individual powers and the common outside factor. -/
theorem colorTermPolynomial_split (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) :
    colorTermPolynomial e z =
      (C (colorPower z) * outsidePolynomial i e) *
        (X (smallLetter i) ^ e (smallLetter i) *
          X (largeLetter i) ^ e (largeLetter i)) := by
  let f := fun j => (X j : MvPolynomial (Fin n) (ColorField n)) ^ e j
  have hj : largeLetter i ∈ Finset.univ.erase (smallLetter i) :=
    Finset.mem_erase.mpr ⟨(smallLetter_lt i).ne', Finset.mem_univ _⟩
  rw [colorTermPolynomial, outsidePolynomial,
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (smallLetter i)),
    ← Finset.mul_prod_erase _ f hj]
  dsimp only [f]
  ring

/-- The second kind of replacement modifies just the displayed two powers. -/
theorem colorTermPolynomial_replace (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) (j : ℕ) :
    colorTermPolynomial (exchangeExponent i e j) z =
      (C (colorPower z) * outsidePolynomial i e) *
        (X (smallLetter i) ^ j *
          X (largeLetter i) ^ (e (smallLetter i) + e (largeLetter i) - j)) := by
  obtain ⟨hs, hl, ho⟩ := exchangeExponent_spec i e j
  rw [colorTermPolynomial_split i, outsidePolynomial_congr i ho, hs, hl]

/-- The first kind of replacement simply exchanges the two powers. -/
theorem colorTermPolynomial_transpose (i : Fin (n-1)) (e : Fin n → ℕ)
    (z : Color n) :
    colorTermPolynomial (e ∘ positionSwap i) z =
      (C (colorPower z) * outsidePolynomial i e) *
        (X (smallLetter i) ^ e (largeLetter i) *
          X (largeLetter i) ^ e (smallLetter i)) := by
  rw [← exchangeExponent_swap, colorTermPolynomial_replace, Nat.add_sub_cancel]

/-- Renaming the two variables exchanges their exponents. -/
theorem colorTermPolynomial_rename (i : Fin (n-1)) (e : Fin n → ℕ) (z : Color n) :
    rename (Equiv.swap (largeLetter i) (smallLetter i)) (colorTermPolynomial e z) =
      colorTermPolynomial (e ∘ positionSwap i) z := by
  rw [colorTermPolynomial, colorTermPolynomial, map_mul, rename_C, map_prod, Equiv.swap_comm]
  apply congrArg (C (colorPower z) * ·)
  apply Fintype.prod_equiv (positionSwap i)
  intro a
  rw [map_pow, rename_X, Function.comp_apply, positionSwap, Equiv.swap_apply_self]

/-- The sum over the two colors at every integer in the half-open interval. -/
theorem exchangeChoices_polynomial (i : Fin (n-1)) (p : ColoredTerm n) :
    let q := C (colorPower p.2) * outsidePolynomial i p.1
    listPolynomial ((exchangeInterval i p.1).toList.flatMap (exchangeChoices i p)) =
      (q + q * C (tau n)) * exchangeSum (X (smallLetter i))
        (X (largeLetter i)) (p.1 (smallLetter i)) (p.1 (largeLetter i)) := by
  have h (l : List ℕ) : listPolynomial (l.flatMap (exchangeChoices i p)) =
      (l.map fun j => listPolynomial (exchangeChoices i p j)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
      simp only [listPolynomial, List.map_append, List.sum_append]
  dsimp only
  rw [h, Finset.sum_map_toList, exchangeSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [exchangeChoices, listPolynomial, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, colorTermPolynomial_replace, colorPower_next, map_mul]
  ring

/-- Algebra of the opposite generator after clearing the variable difference. -/
theorem polynomialExchange_identity {R : Type*} [CommRing R] [CharP R 2]
    (x y t q : R) (a b : ℕ) :
    (x - y) * (q * t * (x ^ b * y ^ a) + (q + q * t) * exchangeSum x y a b) =
      (t - 1) * x * (q * (x ^ a * y ^ b)) +
        (x - t * y) * (q * (x ^ b * y ^ a)) := by
  rw [show q + q * t = q * (t - 1) by rw [CharTwo.sub_eq_add]; ring]
  linear_combination q * (t - 1) * exchangeSum_mul x y a b

/-- Formula for one replacement in the full polynomial ring. -/
theorem exchangeOutputs_polynomial (i : Fin (n-1)) (p : ColoredTerm n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    listPolynomial (exchangeOutputs i p) =
      polynomialOperator n (tau n) true i (colorTermPolynomial p.1 p.2) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  change colorTermPolynomial (p.1 ∘ positionSwap i) (nextColor p.2) +
    listPolynomial ((exchangeInterval i p.1).toList.flatMap (exchangeChoices i p)) =
      polynomialExchange (tau n) (smallLetter_lt i).ne' (colorTermPolynomial p.1 p.2)
  apply mul_left_cancel₀ (MarkedPolynomial.markDifference_ne_zero (smallLetter_lt i).ne')
  rw [polynomialExchange_numerator, colorTermPolynomial_rename, exchangeChoices_polynomial,
    colorTermPolynomial_transpose, colorTermPolynomial_transpose, colorTermPolynomial_split i,
    colorPower_next, map_mul, map_sub, map_one]
  rw [mul_right_comm (C (colorPower p.2)) (C (tau n))]
  exact polynomialExchange_identity _ _ _ _ _ _

/-- A generator applied to the whole current list. -/
theorem exchangeList_polynomial (i : Fin (n-1)) (ps : List (ColoredTerm n)) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    listPolynomial (ps.flatMap (exchangeOutputs i)) =
      polynomialOperator n (tau n) true i (listPolynomial ps) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  induction ps with
  | nil => simp [listPolynomial]
  | cons p ps ih =>
    rw [List.flatMap_cons]
    change listPolynomial (exchangeOutputs i p ++ _) =
      polynomialOperator n (tau n) true i (colorTermPolynomial p.1 p.2 + listPolynomial ps)
    rw [map_add, ← exchangeOutputs_polynomial, ← ih]
    simp only [listPolynomial, List.map_append, List.sum_append]

/-- Successive replacements give the polynomial operator product in reverse time order. -/
theorem exchangePass_polynomial (r : List (Fin (n-1))) (ps : List (ColoredTerm n)) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    listPolynomial (exchangePass r ps) =
      oppositeProduct (polynomialOperator n (tau n) true) r (listPolynomial ps) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [exchangePass, oppositeProduct, Module.End.mul_apply, exchangeList_polynomial, ih]

/-- The entire upper column immediately before discarding any pair. -/
theorem upperTerms_polynomial {lam : Nat.Partition n}
    (e : Admissible n (partitionRow lam.conjugate)) (z : Color n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    listPolynomial (upperTerms lam e z) =
      oppositeProduct (polynomialOperator n (tau n) true) (sortingSteps lam)
        (C (colorPower z) * blockMonomial (ColorField n) e) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [upperTerms, exchangePass_polynomial, listPolynomial, initialTerms, List.map_map,
    Finset.sum_map_toList, blockMonomial, Finset.mul_sum]
  rfl

end LeanSF.QtKostka
