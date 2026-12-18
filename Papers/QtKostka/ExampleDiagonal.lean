module

public import Papers.QtKostka.SquareKeys

/-!
# The square diagonal and its specialization

These computations concern the polynomials themselves, including their
coefficient powers before specialization. The replacement word is checked
coordinate by coordinate against the second filling.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

/-- Prefix contents of the first word in order. -/
theorem square_prefix (a : Fin 4) :
    prefixContent squareV a.val =
      ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 0]] a := by
  funext i
  fin_cases a <;> fin_cases i <;> decide

/-- Prefix contents of the second word in order. -/
theorem square_prefix_replacement (a : Fin 4) :
    prefixContent squareV' a.val =
      ![![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![2, 0, 0, 1]] a := by
  funext i
  fin_cases a <;> fin_cases i <;> decide

/-- The diagonal with independent variables and an arbitrary parameter. -/
theorem square_diagonal {K : Type*} [Field K] (t : K) :
    wordDelta 2 squareY t squareV =
      (X 1 - X 0) * (X 2 - X 0) * (C t * X 1 - C t * X 0) := by
  rw [wordDelta, Fin.prod_univ_four]
  simp only [wordBlock, square_smaller]
  change (∏ k ∈ ({0} : Finset (Fin 4)), (wordValue t squareV 0 -
          nextValue t (prefixContent squareV (0 : Fin 4).val) k)) *
      (∏ k ∈ ({0} : Finset (Fin 4)), (wordValue t squareV 1 -
          nextValue t (prefixContent squareV (1 : Fin 4).val) k)) *
      (∏ k ∈ (∅ : Finset (Fin 4)), (wordValue t squareV 2 -
          nextValue t (prefixContent squareV (2 : Fin 4).val) k)) *
      (∏ k ∈ ({0} : Finset (Fin 4)), (wordValue t squareV 3 -
          nextValue t (prefixContent squareV (3 : Fin 4).val) k)) = _
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, wordValue, nextValue, square_prefix]
  change (C (t ^ 0) * X 1 - C (t ^ 0) * X 0) * (C (t ^ 0) * X 2 - C (t ^ 0) * X 0) *
    (C (t ^ 1) * X 1 - C (t ^ 1) * X 0) = _
  simp

/-- The four values of the replacement word before applying ψ. -/
theorem square_replacement_values {K : Type*} [Field K] (t : K) :
    wordValue t squareV' = ![X 0, C t * X 0, X 3, X 1] := by
  funext a
  rw [wordValue, nextValue, square_prefix_replacement]
  fin_cases a <;> simp [squareV']

/-- The original box labeling gives the stated coordinates of 1423. -/
theorem squareS_coordinates :
    coordinates squareShape squareS = ![tau 4 ^ 4, tau 4 ^ 5, tau 4 ^ 2, tau 4] := by
  funext i
  rw [coordinates_apply, squareShape_labels]
  change tau 4 ^ (![4, 1, 5, 2] (![0, 2, 3, 1] i)) = _
  fin_cases i <;> simp

/-- The complete specialized product, its exact formal degree, and nonvanishing. -/
theorem square_delta_specialized :
    let _ : Fact (Irreducible (colorPolynomial 4)) := ⟨colorPolynomial_irreducible 4⟩
    let p := wordDelta 2 squareY (tau 4) squareV
    p.totalDegree = 3 ∧
      segmentEval squareShape p =
        (tau 4 - tau 4 ^ 4) * (tau 4 ^ 5 - tau 4 ^ 4) * (tau 4 ^ 2 - tau 4 ^ 5) ∧
      segmentEval squareShape p ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial 4)) := ⟨colorPolynomial_irreducible 4⟩
  have ht : tau 4 ≠ 0 := (tau_isPrimitiveRoot 4).ne_zero (Nat.ne_zero_of_lt (twice_lt_colorModulus 4))
  have he : segmentEval squareShape (wordDelta 2 squareY (tau 4) squareV) =
      (tau 4 - tau 4 ^ 4) * (tau 4 ^ 5 - tau 4 ^ 4) * (tau 4 ^ 2 - tau 4 ^ 5) := by
    have hc : segmentEval squareShape (C (tau 4)) = tau 4 := by
      rw [segmentEval, aeval_C]
      rfl
    rw [square_diagonal]
    simp only [map_mul, map_sub, hc, segmentEval_X, squareShape_labels]
    change (tau 4 ^ 1 - tau 4 ^ 4) * (tau 4 ^ 5 - tau 4 ^ 4) *
      (tau 4 * tau 4 ^ 1 - tau 4 * tau 4 ^ 4) = _
    rw [← pow_succ', ← pow_succ', pow_one]
  exact ⟨(wordDelta_degree ht _ _ _).trans square_wordDegree, he, he.trans_ne example_A11_nonzero⟩

/-- The specialized replacement word gives the full coordinate vector of T'. -/
theorem square_replacement_specialization :
    let _ : Fact (Irreducible (colorPolynomial 4)) := ⟨colorPolynomial_irreducible 4⟩
    (fun a => segmentEval squareShape (wordValue (tau 4) squareV' a)) =
      coordinates squareShape squareS := by
  let _ : Fact (Irreducible (colorPolynomial 4)) := ⟨colorPolynomial_irreducible 4⟩
  have h : descents squareShape squareS ⊆ replacementCuts {0} 0 := by
    rw [squareS_descents, Finset.singleton_subset_iff, mem_replacementCuts]
    decide
  have hw : squareV' = segmentWord squareShape (replacementCuts {0} 0) squareS := squareS_word.symm
  dsimp only
  rw [hw]
  exact funext (segmentEval_wordValue h)

end LeanSF.QtKostka
