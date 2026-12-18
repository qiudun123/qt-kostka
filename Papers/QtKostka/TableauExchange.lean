module

public import Papers.QtKostka.TableauSwitch

/-!
# Adjacent exchanges on tableau functions

The ambient exchange here uses the shifted diagonal contents. It is restricted to standard tableaux
by extending a function by zero and evaluating only at standard inputs.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T : StandardWord n}

/-- The space of functions on standard tableaux with values in the specified field. -/
abbrev TableauSpace (lam : Nat.Partition n) := SYT lam → ColorField n

/-- Extend a function on standard tableaux by zero on all other permutations. -/
noncomputable def extendTableau (lam : Nat.Partition n) :
    TableauSpace lam →ₗ[ColorField n] (StandardWord n → ColorField n) where
  toFun f T := if h : TableauStandard lam T then f ⟨T,h⟩ else 0
  map_add' f g := by
    funext T
    by_cases h : TableauStandard lam T <;> simp [h]
  map_smul' a f := by
    funext T
    by_cases h : TableauStandard lam T <;> simp [h]

/-- On a standard tableau extension retains exactly the original value. -/
theorem extendTableau_on (f : TableauSpace lam) (x : SYT lam) :
    extendTableau lam f x.val = f x := by
  change (if h : TableauStandard lam x.val then f ⟨x.val,h⟩ else 0) = f x
  rw [dite_eq_left x.property]

/-- At a nonstandard permutation the extension vanishes. -/
theorem extendTableau_off (f : TableauSpace lam) (h : ¬ TableauStandard lam T) :
    extendTableau lam f T = 0 := dite_eq_right h

/-- The ambient operator is evaluated at the contents of the two labels. -/
noncomputable def contentExchange (lam : Nat.Partition n) (i : Fin (n-1)) :
    Module.End (ColorField n) (StandardWord n → ColorField n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact orbitExchange (tau n) (contentPower lam) (smallLetter i) (largeLetter i)

/-- The explicit exchange at any permutation. -/
theorem contentExchange_apply (lam : Nat.Partition n) (i : Fin (n-1))
    (F : StandardWord n → ColorField n) (T : StandardWord n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    contentExchange lam i F T = exchange (tau n) (tableauValue lam T (smallLetter i))
      (tableauValue lam T (largeLetter i)) (F T) (F (adjacentWord i T)) := rfl

/-- The seminormal operator on the standard tableau space. -/
noncomputable def tableauOperator (lam : Nat.Partition n) (i : Fin (n-1)) :
    Module.End (ColorField n) (TableauSpace lam) :=
  (LinearMap.funLeft (ColorField n) (ColorField n) (fun T : SYT lam => T.val)).comp
    ((contentExchange lam i).comp (extendTableau lam))

/-- At a standard tableau the switched value is zero if the switch is forbidden. -/
theorem tableauOperator_apply (i : Fin (n-1)) (f : TableauSpace lam) (x : SYT lam) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    tableauOperator lam i f x = exchange (tau n) (tableauValue lam x.val (smallLetter i))
      (tableauValue lam x.val (largeLetter i)) (f x)
      (extendTableau lam f (adjacentWord i x.val)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  change contentExchange lam i (extendTableau lam f) x.val = _
  rw [contentExchange_apply, extendTableau_on]

end LeanSF.QtKostka
