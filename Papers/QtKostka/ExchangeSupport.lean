module

public import Papers.QtKostka.InvariantFunctions
public import Papers.QtKostka.ExchangePairing

/-!
# The moving term and the diagonal term

Track the coefficient of the adjacent word in both orders. In the
pairing computation isolate the sum of the two fractions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {i : Fin (n-1)} {T : StandardWord n} {rev : Bool}

/-- The actual moving coefficient in the forbidden direction vanishes. -/
theorem moving_zero (h : beforeCut rev (descents μ T) (descents μ (adjacentWord i T))) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    moveWeight (tau n) (coordinates μ T (fromLetter rev i))
      (coordinates μ T (toLetter rev i)) = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [moveWeight_eq _ ((coordinates_injective μ T).ne (fromLetter_ne rev i)),
    adjacent_vertical h,sub_self,zero_div]

/-- A nonzero moving term lies in the specified closed interval for the chosen order. -/
theorem moving_support {D : Finset (Fin n)} {f : StandardWord n → ColorField n}
    (hf : ∀ U : StandardWord n, beforeCut rev (descents μ U) D → f U = 0) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    moveWeight (tau n) (coordinates μ T (fromLetter rev i))
      (coordinates μ T (toLetter rev i)) * f (adjacentWord i T) ≠ 0 →
    if rev then
      descentKey (descents μ T) ≤ descentKey (descents μ (adjacentWord i T)) ∧
      descentKey (descents μ (adjacentWord i T)) ≤ descentKey D
    else
      descentKey D ≤ descentKey (descents μ (adjacentWord i T)) ∧
      descentKey (descents μ (adjacentWord i T)) ≤ descentKey (descents μ T) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  intro h
  have ha : ¬ beforeCut rev (descents μ T) (descents μ (adjacentWord i T)) :=
    fun ht => h (by rw [moving_zero ht,zero_mul])
  have hb : ¬ beforeCut rev (descents μ (adjacentWord i T)) D :=
    fun ht => h (by rw [hf _ ht,mul_zero])
  cases rev <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact ⟨le_of_not_gt (show ¬ _ < _ from hb), le_of_not_gt (show ¬ _ < _ from ha)⟩
  · exact ⟨le_of_not_gt ha, le_of_not_gt hb⟩

/-- Common diagonal weight in the characteristic-two adjoint calculation. -/
theorem diagonal_fractions {K : Type*} [Field K] {x y : K} (h : x ≠ y) :
    y / (y - x) + x / (x - y) = 1 := by
  rw [← neg_sub y x,div_neg,← sub_eq_add_neg,← sub_div,div_self (sub_ne_zero.mpr h.symm)]

/-- The intermediate sum after cancellation of the two moving terms. -/
theorem diagonal_pairing {K : Type*} [Field K] [CharP K 2] (t : K) {x : Fin n → K}
    (hx : Function.Injective x) {a b : Fin n} (hab : a ≠ b) (f g : StandardWord n → K) :
    pairing K _ (orbitExchange t x a b f) g + pairing K _ f (orbitExchange t x b a g) =
      (t-1) * ∑ T, (wordCoordinates x T b / (wordCoordinates x T b - wordCoordinates x T a) +
        wordCoordinates x T a / (wordCoordinates x T a - wordCoordinates x T b)) * f T * g T := by
  rw [orbitExchange_adjoint t hx hab, pairing_apply]
  refine congrArg ((t-1) * ·) (Finset.sum_congr rfl fun T _ => ?_)
  rw [diagonal_fractions ((wordCoordinates_injective hx T).ne hab),one_mul]


end LeanSF.QtKostka
