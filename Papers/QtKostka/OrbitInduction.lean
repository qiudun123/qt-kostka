module

public import Papers.QtKostka.HeckeActions
public import Papers.QtKostka.PolynomialOrbit
public import Papers.QtKostka.SortingAdjoint

/-!
# Operator identities on the permutation orbit

Keep the substitution, specialization, and restriction steps separate.
The orbit operators are specializations of the two polynomial operators.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)} {rev : Bool}

/-- Relabeling the variables and switching the letters give the same evaluation. -/
theorem eval_switchLetters {R : Type*} [CommRing R] (x : Fin n → R) (T : StandardWord n)
    (i j : Fin n) (p : MvPolynomial (Fin n) R) :
    eval (wordCoordinates x (switchLetters i j T)) p =
      eval (wordCoordinates x T) (rename (Equiv.swap i j) p) := by
  rw [eval_rename]
  rfl

/-- Intertwining for both polynomial actions at the finite-field parameter. -/
theorem polynomial_to_filling (μ : Nat.Partition n) (rev : Bool) (i : Fin (n-1))
    (p : MvPolynomial (Fin n) (ColorField n)) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    evaluateWords (readingValues μ) (polynomialOperator n (tau n) rev i p) =
      fillingOperator μ rev i (evaluateWords (readingValues μ) p) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  funext T
  exact polynomialExchange_eval (RingHom.id _) (tau n) (fromLetter_ne rev i)
    (readingValues_injective μ) p T

/-- Products of arbitrary length descend in either order, with the same lift. -/
theorem FiberLift.product {F : StandardWord n → ColorField n}
    {f : DescentFiber μ D → ColorField n} (h : FiberLift rev F f) (r : List (Fin (n-1))) :
    FiberLift rev (oppositeProduct (fillingOperator μ rev) r F)
      (oppositeProduct (fiberOperator μ D rev) r f) := by
  induction r with
  | nil => exact h
  | cons i _ ih => exact ih.exchange i

/-- A function constant on this one adjacent pair is acted on there by multiplication
by the parameter, without requiring equality on any other pair. -/
theorem scalar_on_pair (μ : Nat.Partition n) (rev : Bool) (i : Fin (n - 1))
    (f : StandardWord n → ColorField n) (T : StandardWord n)
    (h : f (adjacentWord i T) = f T) :
    fillingOperator μ rev i f T = tau n * f T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  change orbitExchange (tau n) (readingValues μ) (fromLetter rev i) (toLetter rev i) f T = _
  rw [orbitExchange_apply,switch_ordered,show
    f (switchLetters (smallLetter i) (largeLetter i) T) = f T from h, exchange, moveWeight]
  ring


end LeanSF.QtKostka
