module

public import Papers.QtKostka.FillingCuts

/-!
# Encoding either order on the doubled alphabet

A true bit denotes a negative letter and a false bit a positive one.
The order is supplied by a bijection with a linearly ordered set.
The auxiliary signed alphabet has one additional bit, forced by the
prescribed sign through a zero weight on the inconsistent choices.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- Embed the chosen signs with their correct tie convention. -/
def markLetter (e : Fin k × Bool ≃ A) (a : Fin k × Bool) : Letter A := toLex (e a, !a.2)

/-- The embedding records both the underlying letter and the sign. -/
theorem markLetter_injective (e : Fin k × Bool ≃ A) : Function.Injective (markLetter e) :=
  fun _ _ he => e.injective (congrArg value he)

/-- Equality at a negative letter is treated as a reversed tie. -/
theorem isNegative_mark (e : Fin k × Bool ≃ A) (a : Fin k × Bool) :
    IsNegative (markLetter e a) ↔ a.2 = true := by
  simp [markLetter, IsNegative]

/-- In alphabet i a positive letter contributes the parameter and a negative one minus one. -/
noncomputable def signFactor (i : Fin 2) (b : Bool) : RationalFunction :=
  if b then -1 else parameter i

/-- The contribution of one letter to the weighted monomial. -/
noncomputable def markWeight (i : Fin 2) (e : Fin k × Bool ≃ A) (x : Letter A) :
    MvPolynomial (Fin k) RationalFunction :=
  let a := e.symm (value x)
  if (ofLex x).2 = !a.2 then MvPolynomial.C (signFactor i a.2) * MvPolynomial.X a.1 else 0

/-- On the prescribed signed letters, read the expected monomial. -/
theorem markWeight_apply (i : Fin 2) (e : Fin k × Bool ≃ A) (a : Fin k × Bool) :
    markWeight i e (markLetter e a) =
      MvPolynomial.C (signFactor i a.2) * MvPolynomial.X a.1 := by
  simp [markWeight, markLetter, value]

/-- Any letter outside the embedded alphabet has zero weight. -/
theorem markWeight_outside (i : Fin 2) (e : Fin k × Bool ≃ A) (x : Letter A)
    (hx : x ∉ Set.range (markLetter e)) : markWeight i e x = 0 := by
  have he : (ofLex x).2 ≠ !(e.symm (value x)).2 := by
    intro he
    apply hx
    refine ⟨e.symm (value x), ?_⟩
    rw [markLetter, Equiv.apply_symm_apply, ← he]
    exact toLex_ofLex x
  exact ite_eq_right he

/-- If all positions belong to the embedded alphabet the entire word lifts. -/
theorem exists_unmarked (e : Fin k × Bool ≃ A) (w : Fin n → Letter A)
    (hw : w ∉ Set.range (fun x : Fin n → Fin k × Bool => markLetter e ∘ x)) :
    ∃ j, w j ∉ Set.range (markLetter e) := by
  by_contra! h
  choose v hv using h
  exact hw ⟨v,funext hv⟩

end LeanSF.QtKostka
