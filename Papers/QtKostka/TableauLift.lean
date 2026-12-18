module

public import Papers.QtKostka.TableauExchange

/-!
# Lifting the restricted tableau action

We only constrain the lift on row-increasing permutations. Among
these permutations it vanishes at those failing the column condition.
Each of these two constraints is preserved under the ambient exchange.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T : StandardWord n} {i : Fin (n-1)}
  {f : TableauSpace lam} {F : StandardWord n → ColorField n}

/-- At a ratio t the diagonal entries are distinct even at a nonstandard permutation. -/
theorem tableau_ratio_ne (h : tableauValue lam T (largeLetter i) =
    tau n * tableauValue lam T (smallLetter i)) :
    tableauValue lam T (smallLetter i) ≠ tableauValue lam T (largeLetter i) := by
  intro he
  have hs := contentPower_succ.mp
    (show contentPower lam (T.symm (largeLetter i)) =
      tau n * contentPower lam (T.symm (smallLetter i)) from h)
  have hx := contentPower_eq.mp
    (show contentPower lam (T.symm (smallLetter i)) =
      contentPower lam (T.symm (largeLetter i)) from he)
  omega

/-- Whenever the ratio is t the other permutation makes no contribution. -/
theorem contentExchange_scalar (h : tableauValue lam T (largeLetter i) =
    tau n * tableauValue lam T (smallLetter i)) (F : StandardWord n → ColorField n) :
    contentExchange lam i F T = tau n * F T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact exchange_vertical (tableau_ratio_ne h) h (F T) (F (adjacentWord i T))

/-- At a switch that restores column increase the moving term also vanishes. -/
theorem column_restored (hc : ¬ TableauColumns lam T)
    (hs : TableauColumns lam (adjacentWord i T)) :
    tableauValue lam T (largeLetter i) = tau n * tableauValue lam T (smallLetter i) := by
  have he := hs.ratio (i := i) (by
    rw [show adjacentWord i (adjacentWord i T) = T from switchLetters_twice _ _ _]
    exact hc)
  rwa [tableauValue_adjacent, tableauValue_adjacent, positionSwap,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at he

/-- A lift records the correct values at standard tableaux and vanishes at column failures
among permutations increasing along rows. -/
def TableauLift (F : StandardWord n → ColorField n) (f : TableauSpace lam) : Prop :=
  (∀ T, TableauRows lam T → ¬ TableauColumns lam T → F T = 0) ∧
    (∀ x : SYT lam, F x.val = f x)

/-- Extension by zero gives such a lift. -/
theorem extendTableau_lift (f : TableauSpace lam) : TableauLift (extendTableau lam f) f :=
  ⟨fun _ _ hc => extendTableau_off f (fun h => hc h.2), extendTableau_on f⟩

/-- Every lift agrees with the extension throughout the row-increasing region. -/
theorem TableauLift.eq (h : TableauLift F f) (hr : TableauRows lam T) :
    F T = extendTableau lam f T := by
  by_cases hc : TableauColumns lam T
  · exact (h.2 ⟨T,hr,hc⟩).trans (extendTableau_on f ⟨T,hr,hc⟩).symm
  · exact (h.1 T hr hc).trans (extendTableau_off f (fun hs => hc hs.2)).symm

/-- Compatibility with each simple exchange. -/
theorem TableauLift.exchange (h : TableauLift F f) (i : Fin (n-1)) :
    TableauLift (contentExchange lam i F) (tableauOperator lam i f) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  constructor
  · intro T hr hc
    by_cases hs : TableauRows lam (adjacentWord i T)
    · by_cases hd : TableauColumns lam (adjacentWord i T)
      · rw [contentExchange_scalar (column_restored hc hd), h.1 T hr hc, mul_zero]
      · rw [contentExchange_apply, h.1 T hr hc, h.1 _ hs hd, QtKostka.exchange, mul_zero,
          mul_zero, add_zero]
    · rw [contentExchange_scalar (hr.ratio hs), h.1 T hr hc, mul_zero]
  · intro x
    change contentExchange lam i F x.val = contentExchange lam i (extendTableau lam f) x.val
    by_cases hs : TableauRows lam (adjacentWord i x.val)
    · rw [contentExchange_apply, contentExchange_apply, h.eq x.property.1, h.eq hs]
    · rw [contentExchange_scalar (x.property.1.ratio hs),
        contentExchange_scalar (x.property.1.ratio hs), h.eq x.property.1]

end LeanSF.QtKostka
