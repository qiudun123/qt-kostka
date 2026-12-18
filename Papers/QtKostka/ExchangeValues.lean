module

public import Papers.QtKostka.ExchangeFactors

/-!
# Evaluation of one complete exchange

The first term of the list has the incremented color. The rest give
two choices for each integer in the half-open interval. Their sum is
the divided-difference contribution to the opposite operator.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- Evaluate a list one term at a time. -/
theorem termValue_cons (μ : Nat.Partition n) (p : ColoredTerm n) (ps : List (ColoredTerm n)) :
    termValue μ (p :: ps) = coloredMonomial μ p.1 p.2 + termValue μ ps := by
  rw [termValue, List.map_cons, List.sum_cons]
  rfl

/-- A list of independent choices can be evaluated by the sum of the contributions. -/
theorem termValue_flatMap {A : Type*} (μ : Nat.Partition n) (f : A → List (ColoredTerm n))
    (l : List A) :
    termValue μ (l.flatMap f) = (l.map fun j => termValue μ (f j)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, termValue_append, ih, List.map_cons, List.sum_cons]

/-- The two choices of color for an individual integer. -/
theorem exchangeChoices_value (μ : Nat.Partition n) (i : Fin (n-1)) (p : ColoredTerm n)
    (T : StandardWord n) (j : ℕ) :
    let q := colorPower p.2 * outsidePowers μ i p.1 T
    termValue μ (exchangeChoices i p j) T = (q + q * tau n) *
      (coordinates μ T (smallLetter i) ^ j * coordinates μ T (largeLetter i) ^
        (p.1 (smallLetter i) + p.1 (largeLetter i) - j)) := by
  simp only [exchangeChoices, termValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Pi.add_apply, coloredMonomial_replace, colorPower_next]
  ring

/-- Evaluate the entire second branch, summing over its distinct integer choices. -/
theorem exchangeChoices_sum (μ : Nat.Partition n) (i : Fin (n-1)) (p : ColoredTerm n)
    (T : StandardWord n) :
    let q := colorPower p.2 * outsidePowers μ i p.1 T
    termValue μ ((exchangeInterval i p.1).toList.flatMap (exchangeChoices i p)) T =
      (q + q * tau n) * exchangeSum (coordinates μ T (smallLetter i))
        (coordinates μ T (largeLetter i)) (p.1 (smallLetter i)) (p.1 (largeLetter i)) := by
  dsimp only
  rw [termValue_flatMap, Finset.sum_map_toList, Finset.sum_apply, exchangeSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => exchangeChoices_value μ i p T j

/-- The action of the opposite generator, explicitly with the two coordinates reversed. -/
theorem opposite_exchange_apply (μ : Nat.Partition n) (i : Fin (n-1))
    (f : StandardWord n → ColorField n) (T : StandardWord n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    fillingOperator μ true i f T =
      exchange (tau n) (coordinates μ T (largeLetter i)) (coordinates μ T (smallLetter i))
        (f T) (f (switchLetters (smallLetter i) (largeLetter i) T)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := (coordinates_injective μ T).ne (smallLetter_lt i).ne'
  dsimp only
  rw [exchange_eq (tau n) h]
  exact (fillingOperator_apply μ true i f T).2

/-- One action of Step 3 on the actual colored monomial, including all multiplicities. -/
theorem exchangeOutputs_value (μ : Nat.Partition n) (i : Fin (n-1)) (p : ColoredTerm n) :
    termValue μ (exchangeOutputs i p) = fillingOperator μ true i (coloredMonomial μ p.1 p.2) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  funext T
  have h := (coordinates_injective μ T).ne (smallLetter_lt i).ne
  have he := opposite_exchange_apply μ i (coloredMonomial μ p.1 p.2) T
  dsimp only at he
  rw [he, coloredMonomial_switch, coloredMonomial_transpose, coloredMonomial_split μ i p.1,
    exchange_powers _ _ h, exchangeOutputs, termValue_cons, Pi.add_apply, exchangeChoices_sum]
  dsimp only
  rw [coloredMonomial_transpose, colorPower_next]
  ring

end LeanSF.QtKostka
